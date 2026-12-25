/*
 * SimplexBarrier-PCC v6 — Reference OS Execution Shim & Concurrency Wrapper
 * =========================================================================
 * Companion header to `simplex_barrier_pcc.h` (does NOT alter the pure ISO C99,
 * zero-syscall safety micro-kernel).
 *
 * Provides two production-grade deployment primitives:
 *   1. `sb_open_verified_beneath(...)` [POSIX / Linux]:
 *      Closes the path-to-inode TOCTOU gap between `sb_galois_canonicalize` and
 *      filesystem execution by opening verified regular files relative to a
 *      pre-opened `safe_root_fd` using Linux `openat2(2)` with:
 *        RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS | RESOLVE_NO_MAGICLINKS
 *      plus `O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK`, and verifying `fstat(fd)` ->
 *      `S_ISREG(st.st_mode)` before returning the descriptor.
 *      If the running kernel returns `ENOSYS` (pre-5.6 Linux) or on non-Linux
 *      POSIX systems, falls back cleanly to component-by-component
 *      `openat(..., O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC)`.
 *      NOTE: Hard links pointing to an inode outside `safe_root_fd` are NOT
 *      distinguishable by pathname resolution; deploy `safe_root_fd` on a
 *      dedicated directory/filesystem where untrusted writers cannot create
 *      hard links. Also consider adding `RESOLVE_NO_XDEV` if submounts are not
 *      expected beneath `safe_root_fd`.
 *
 *   2. `sb_concurrent_shield_t` [POSIX `pthread_mutex_t` / Windows `SRWLOCK`]:
 *      EXPLICIT CONCURRENCY CONTRACT:
 *        - `sb_shield_step`, `sb_revoke_caps`, and `sb_audit_verify_chain` are
 *          single-writer functions with NO internal locking. Calling them
 *          concurrently on the same `sb_state_t` without external
 *          synchronization is undefined behavior (data race).
 *        - `sb_concurrent_shield_t` enforces strict mutual exclusion around a
 *          caller-owned immutable `const sb_policy_t *` and an owned
 *          `sb_state_t` via `pthread_mutex_t` (POSIX) or `SRWLOCK` (Windows).
 *        - `policy` MUST remain immutable and valid for the entire lifetime of
 *          the `sb_concurrent_shield_t` instance.
 *        - `sb_concurrent_step`, `sb_concurrent_step_auto_seq`,
 *          `sb_concurrent_revoke_caps`, `sb_concurrent_verify_audit`, and
 *          `sb_concurrent_snapshot` are thread-safe across arbitrary caller
 *          threads once initialized via `sb_concurrent_init` and before
 *          `sb_concurrent_destroy`.
 *        - **`sb_concurrent_step(cs, ctx, prop)` is the PRIMARY replay-safe
 *          API:** it preserves the hardware/TCB monotonic `ctx->sensor_seq`
 *          inside `cs->lock` and rejects stale/replayed frames with
 *          `SB_ERR_INVALID_SENSOR`. Callers requiring sensor replay protection
 *          MUST use `sb_concurrent_step` with externally-serialized/monotonic
 *          sensor sequence numbers.
 *        - **`sb_concurrent_step_auto_seq(cs, ctx, prop)` provides NO sensor
 *          replay protection:** it unconditionally overwrites `ctx.sensor_seq`
 *          with a lock-ordered counter inside `cs->lock`. Use it ONLY for
 *          mutex/scheduling tests or when frame freshness is already guaranteed
 *          externally before calling the shield.
 *        - Do NOT invoke `sb_concurrent_*` recursively from a signal handler or
 *          while already holding `cs`'s lock (non-recursive mutex contract).
 *
 * Compile requirement (Linux): define `_DEFAULT_SOURCE` (NOT `_GNU_SOURCE`,
 * which enables C23 `_Generic` string macros under glibc 2.43+ and triggers
 * `-Wc11-extensions` under `-std=c99 -Wpedantic`) before system headers so
 * `syscall(2)` and `O_CLOEXEC`/`O_NOFOLLOW` are exposed. Link with `-pthread`.
 */

#ifndef SB_EXEC_SHIM_H
#define SB_EXEC_SHIM_H

#if defined(_WIN32)
#  ifndef WIN32_LEAN_AND_MEAN
#    define WIN32_LEAN_AND_MEAN
#  endif
#  include <windows.h>
#else
#  if !defined(_DEFAULT_SOURCE) && !defined(_GNU_SOURCE) && !defined(_POSIX_C_SOURCE)
#    define _POSIX_C_SOURCE 200809L
#  endif
#  include <errno.h>
#  include <fcntl.h>
#  include <pthread.h>
#  include <sys/stat.h>
#  include <sys/types.h>
#  include <unistd.h>
#  if defined(__linux__)
#    include <linux/openat2.h>
#    include <sys/syscall.h>
#  endif
#endif

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#include "simplex_barrier_pcc.h"

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * 1. POSIX / Linux Verified OS Execution Shim (`openat2` + `O_NOFOLLOW`)
 * ============================================================================ */
#if !defined(_WIN32)

static inline bool sb_shim_valid_rel_subpath(const char *rel) {
    if (!rel || rel[0] == '\0' || rel[0] == '/') return false;
    size_t len = strlen(rel);
    if (len >= SB_MAX_PATH || rel[len - 1u] == '/') return false;

    size_t i = 0u;
    while (i < len) {
        size_t start = i;
        while (i < len && rel[i] != '/') {
            if (rel[i] == '\\' || rel[i] == '%') return false;
            i++;
        }
        size_t slen = i - start;
        if (!sb_valid_segment(rel + start, slen)) return false;
        if (i < len && rel[i] == '/') i++;
    }
    return true;
}

static inline int sb_open_beneath_fallback_openat(
    int safe_root_fd, const char *rel, int open_flags, mode_t mode
) {
    int cur_fd = safe_root_fd;
    size_t i = 0u;
    char seg[SB_MAX_PATH];

    for (;;) {
        size_t start = i;
        while (rel[i] != '\0' && rel[i] != '/') {
            i++;
        }
        size_t slen = i - start;
        if (slen == 0u || slen >= sizeof(seg)) {
            if (cur_fd != safe_root_fd) (void)close(cur_fd);
            errno = EINVAL;
            return -1;
        }
        memcpy(seg, rel + start, slen);
        seg[slen] = '\0';

        if (rel[i] == '\0') {
            int fd = openat(cur_fd, seg, open_flags, mode);
            int saved = errno;
            if (cur_fd != safe_root_fd) (void)close(cur_fd);
            errno = saved;
            return fd;
        }

        int next_fd = openat(cur_fd, seg, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
        int saved = errno;
        if (cur_fd != safe_root_fd) (void)close(cur_fd);
        if (next_fd < 0) {
            errno = saved;
            return -1;
        }
        cur_fd = next_fd;
        i++; /* skip '/' */
    }
}

/*
 * Opens a regular file verified by a `sb_exec_grant_t` strictly beneath `safe_root_fd`.
 *
 * Preconditions:
 *   - `safe_root_fd >= 0` is an open directory descriptor for `allowed_prefix`.
 *   - `allowed_prefix` is a valid canonical prefix (e.g., `"/safe/"`).
 *   - `grant != NULL && grant->discrete_granted == true`.
 *   - `grant->canon_path` starts literally (byte-for-byte, case-sensitive) with
 *     the normalized `allowed_prefix` followed by `'/'` and a valid relative
 *     subpath with zero empty/`"."`/`".."` segments.
 *
 * Returns a regular-file descriptor `>= 0` on success, or `-1` with `errno` set
 * (e.g., `EACCES`, `EINVAL`, `ELOOP`, `EXDEV`, `EISDIR`, `ENOENT`).
 */
static inline int sb_open_verified_beneath(
    int                    safe_root_fd,
    const char            *allowed_prefix,
    const sb_exec_grant_t *grant,
    int                    oflags,
    mode_t                 mode
) {
    if (safe_root_fd < 0 || !allowed_prefix || !grant) {
        errno = EINVAL;
        return -1;
    }
    if (!grant->discrete_granted) {
        errno = EACCES;
        return -1;
    }
    if (!sb_is_canonical_config_path(allowed_prefix, true)) {
        errno = EINVAL;
        return -1;
    }
    if (memchr(grant->canon_path, '\0', SB_MAX_PATH) == NULL) {
        errno = EINVAL;
        return -1;
    }
    if (!sb_is_canonical_config_path(grant->canon_path, false)) {
        errno = EINVAL;
        return -1;
    }

    size_t plen = strlen(allowed_prefix);
    if (allowed_prefix[plen - 1u] == '/') plen--;

    size_t clen = strlen(grant->canon_path);
    if (clen <= plen + 1u ||
        memcmp(grant->canon_path, allowed_prefix, plen) != 0 ||
        grant->canon_path[plen] != '/') {
        errno = EACCES;
        return -1;
    }

    const char *rel = grant->canon_path + plen + 1u;
    if (!sb_shim_valid_rel_subpath(rel)) {
        errno = EINVAL;
        return -1;
    }

    /* Strictly forbid directory/path-only opens; shim guarantees S_ISREG. */
    if ((oflags & O_DIRECTORY) != 0) {
        errno = EINVAL;
        return -1;
    }
#ifdef O_PATH
    if ((oflags & O_PATH) != 0) {
        errno = EINVAL;
        return -1;
    }
#endif

    int added_nonblock = ((oflags & O_NONBLOCK) == 0) ? 1 : 0;
    int open_flags = oflags | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK;
    int fd = -1;

#if defined(__linux__) && defined(SYS_openat2) && defined(RESOLVE_BENEATH)
    {
        bool need_mode = ((open_flags & O_CREAT) != 0);
#  ifdef O_TMPFILE
        if ((open_flags & O_TMPFILE) == O_TMPFILE) need_mode = true;
#  endif
        struct open_how how;
        memset(&how, 0, sizeof(how));
        how.flags = (uint64_t)(unsigned int)open_flags;
        how.mode  = need_mode ? (uint64_t)(unsigned int)(mode & 07777u) : 0ULL;
        how.resolve = (uint64_t)(RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS | RESOLVE_NO_MAGICLINKS);

        long r = syscall(SYS_openat2, safe_root_fd, rel, &how, sizeof(how));
        if (r >= 0) {
            fd = (int)r;
        } else if (errno == ENOSYS) {
            fd = sb_open_beneath_fallback_openat(safe_root_fd, rel, open_flags, mode);
        } else {
            return -1;
        }
    }
#else
    fd = sb_open_beneath_fallback_openat(safe_root_fd, rel, open_flags, mode);
#endif

    if (fd < 0) return -1;

    struct stat st;
    if (fstat(fd, &st) != 0) {
        int saved = errno;
        (void)close(fd);
        errno = saved;
        return -1;
    }
    if (!S_ISREG(st.st_mode)) {
        (void)close(fd);
        if (S_ISLNK(st.st_mode))      errno = ELOOP;
        else if (S_ISDIR(st.st_mode)) errno = EISDIR;
        else                          errno = EINVAL;
        return -1;
    }

    if (added_nonblock) {
        int fl = fcntl(fd, F_GETFL, 0);
        if (fl >= 0 && (fl & O_NONBLOCK) != 0) {
            (void)fcntl(fd, F_SETFL, fl & ~O_NONBLOCK);
        }
    }
    return fd;
}

#endif /* !defined(_WIN32) */

/* ============================================================================
 * 2. Thread-Safe Single-Writer Wrapper (`sb_concurrent_shield_t`)
 * ============================================================================ */

typedef struct {
#if defined(_WIN32)
    SRWLOCK            lock;
#else
    pthread_mutex_t    lock;
#endif
    const sb_policy_t *policy;      /* Caller-owned immutable policy */
    sb_state_t         state;       /* Protected strictly by `lock` */
    bool               initialized;
} sb_concurrent_shield_t;

static inline int sb_concurrent_init(
    sb_concurrent_shield_t *cs,
    const sb_policy_t      *policy,
    const sb_state_t       *init_state
) {
    if (!cs || !policy || !init_state) return -1;
    memset(cs, 0, sizeof(*cs));
#if defined(_WIN32)
    InitializeSRWLock(&cs->lock);
#else
    int rc = pthread_mutex_init(&cs->lock, NULL);
    if (rc != 0) return rc;
#endif
    cs->policy      = policy;
    cs->state       = *init_state;
    cs->initialized = true;
    return 0;
}

static inline void sb_concurrent_destroy(sb_concurrent_shield_t *cs) {
    if (!cs || !cs->initialized) return;
    cs->initialized = false;
    cs->policy      = NULL;
#if !defined(_WIN32)
    (void)pthread_mutex_destroy(&cs->lock);
#endif
}

static inline void sb_concurrent_lock(sb_concurrent_shield_t *cs) {
#if defined(_WIN32)
    AcquireSRWLockExclusive(&cs->lock);
#else
    (void)pthread_mutex_lock(&cs->lock);
#endif
}

static inline void sb_concurrent_unlock(sb_concurrent_shield_t *cs) {
#if defined(_WIN32)
    ReleaseSRWLockExclusive(&cs->lock);
#else
    (void)pthread_mutex_unlock(&cs->lock);
#endif
}

/* Primary replay-safe API: preserves caller/TCB `ctx->sensor_seq` inside `cs->lock`
 * so stale/replayed sensor frames are rejected with `SB_ERR_INVALID_SENSOR`. */
static inline sb_exec_grant_t sb_concurrent_step(
    sb_concurrent_shield_t *cs,
    const sb_sensor_ctx_t  *ctx,
    const sb_proposal_t    *prop
) {
    sb_exec_grant_t fail_grant;
    memset(&fail_grant, 0, sizeof(fail_grant));
    fail_grant.discrete_granted       = false;
    fail_grant.continuous_used_backup = true;
    fail_grant.reason                 = SB_ERR_INVALID_STATE;

    if (!cs || !cs->initialized || !cs->policy) {
        return fail_grant;
    }

    sb_concurrent_lock(cs);
    sb_exec_grant_t grant = sb_shield_step(cs->policy, &cs->state, ctx, prop);
    sb_concurrent_unlock(cs);
    return grant;
}

/* Convenience variant with NO sensor replay protection: unconditionally stamps a
 * lock-ordered `ctx.sensor_seq` inside `cs->lock`. Use ONLY for mutex/scheduling
 * tests or callers that already enforce sensor freshness externally; callers
 * needing replay rejection MUST use `sb_concurrent_step` instead.
 * If `last_sensor_seq == UINT64_MAX`, keeps `ctx.sensor_seq = UINT64_MAX` so
 * `sb_shield_step` fails closed with `SB_ERR_INVALID_SENSOR` without wrapping. */
static inline sb_exec_grant_t sb_concurrent_step_auto_seq(
    sb_concurrent_shield_t *cs,
    sb_sensor_ctx_t         ctx,
    const sb_proposal_t    *prop
) {
    sb_exec_grant_t fail_grant;
    memset(&fail_grant, 0, sizeof(fail_grant));
    fail_grant.discrete_granted       = false;
    fail_grant.continuous_used_backup = true;
    fail_grant.reason                 = SB_ERR_INVALID_STATE;

    if (!cs || !cs->initialized || !cs->policy) {
        return fail_grant;
    }

    sb_concurrent_lock(cs);
    if (!cs->state.has_stepped) {
        ctx.sensor_seq = 1u;
    } else if (cs->state.last_sensor_seq < UINT64_MAX) {
        ctx.sensor_seq = cs->state.last_sensor_seq + 1u;
    } else {
        ctx.sensor_seq = UINT64_MAX; /* fail closed via replay check; never wrap */
    }
    sb_exec_grant_t grant = sb_shield_step(cs->policy, &cs->state, &ctx, prop);
    sb_concurrent_unlock(cs);
    return grant;
}

static inline bool sb_concurrent_revoke_caps(
    sb_concurrent_shield_t *cs,
    uint64_t                revoke_mask
) {
    if (!cs || !cs->initialized) return false;
    sb_concurrent_lock(cs);
    bool aborted = sb_revoke_caps(&cs->state, revoke_mask);
    sb_concurrent_unlock(cs);
    return aborted;
}

static inline bool sb_concurrent_verify_audit(sb_concurrent_shield_t *cs) {
    if (!cs || !cs->initialized) return false;
    sb_concurrent_lock(cs);
    bool ok = sb_audit_verify_chain(&cs->state);
    sb_concurrent_unlock(cs);
    return ok;
}

static inline bool sb_concurrent_snapshot(
    sb_concurrent_shield_t *cs,
    sb_state_t             *out_state
) {
    if (!cs || !cs->initialized || !out_state) return false;
    sb_concurrent_lock(cs);
    *out_state = cs->state;
    sb_concurrent_unlock(cs);
    return true;
}

#ifdef __cplusplus
}
#endif

#endif /* SB_EXEC_SHIM_H */
