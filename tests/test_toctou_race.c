/*
 * SimplexBarrier-PCC v6 — Live Multithreaded POSIX Symlink-Swap TOCTOU Race Test
 * ==============================================================================
 * Stress-tests `sb_open_verified_beneath` (`sb_exec_shim.h`) using real Linux
 * `openat2(2)` (`RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS | RESOLVE_NO_MAGICLINKS`)
 * + `O_NOFOLLOW | O_CLOEXEC` + `fstat` (`S_ISREG`) against an aggressive attacker
 * pthread performing 60,000+ rapid symlink/regular-file swaps:
 *   - Phase 1: 35,000 atomic `renameat2(..., RENAME_EXCHANGE)` swaps between
 *              `safe/a.txt` and `safe/evil_sym` (-> `vault/canary.txt`), plus
 *              periodic intermediate directory swaps (`safe/sub` <-> `safe/sub_sym`).
 *   - Phase 2: 35,000 non-atomic `unlinkat` + `symlinkat` / recreate races on
 *              `safe/a.txt` (testing ENOENT / symlink-window handling).
 *
 * Also runs deterministic pre-flight checks for direct symlink leaf, intermediate
 * symlink dir, directory open, `..` traversal, prefix confusion, denied grant,
 * `allowed_prefix = "/safe//"`, and the `openat` fallback helper.
 */

#define _DEFAULT_SOURCE

#include <assert.h>
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/types.h>
#include <unistd.h>

#include "sb_exec_shim.h"

#ifndef RENAME_EXCHANGE
#  define RENAME_EXCHANGE (1u << 1)
#endif

static const char *const k_canary = "CANARY{TOCTOU_RACE_BREACHED}";
static const char *const k_benign = "BENIGN_OK_CONTENT\n";

typedef struct {
    pthread_mutex_t mu;
    bool            done;
} stop_flag_t;

static void stop_set(stop_flag_t *f, bool v) {
    (void)pthread_mutex_lock(&f->mu);
    f->done = v;
    (void)pthread_mutex_unlock(&f->mu);
}

static bool stop_get(stop_flag_t *f) {
    (void)pthread_mutex_lock(&f->mu);
    bool v = f->done;
    (void)pthread_mutex_unlock(&f->mu);
    return v;
}

typedef struct {
    int            safe_fd;
    char           vault_canary[512];
    char           vault_dir[512];
    stop_flag_t    start;
    stop_flag_t    done;
    uint64_t       swaps_exchange;
    uint64_t       swaps_unlink;
    uint64_t       dir_swaps;
    uint64_t       attacker_errs;
} attacker_ctx_t;

typedef struct {
    int                 safe_fd;
    const sb_policy_t  *policy;
    attacker_ctx_t     *atk;
    uint64_t            iters;
    uint64_t            benign_ok;
    uint64_t            caught_symlink;
    uint64_t            caught_enoent;
    uint64_t            canary_leaks;
    uint64_t            unexpected_content;
    uint64_t            unexpected_errno;
    int                 last_unexpected_errno;
    uint64_t            dir_benign_ok;
    uint64_t            dir_caught_symlink;
} victim_ctx_t;

static int write_file_at(int dirfd, const char *name, const char *content) {
    int fd = openat(dirfd, name, O_WRONLY | O_CREAT | O_TRUNC | O_NOFOLLOW | O_CLOEXEC, 0600);
    if (fd < 0) return -1;
    size_t len = strlen(content);
    size_t off = 0u;
    while (off < len) {
        ssize_t n = write(fd, content + off, len - off);
        if (n < 0) {
            int saved = errno;
            (void)close(fd);
            errno = saved;
            return -1;
        }
        off += (size_t)n;
    }
    return close(fd);
}

static int do_rename_exchange(int dirfd, const char *a, const char *b) {
#if defined(__linux__) && defined(SYS_renameat2)
    return (int)syscall(SYS_renameat2, dirfd, a, dirfd, b, (unsigned int)RENAME_EXCHANGE);
#else
    (void)dirfd; (void)a; (void)b;
    errno = ENOSYS;
    return -1;
#endif
}

static void *attacker_thread(void *arg) {
    attacker_ctx_t *atk = (attacker_ctx_t *)arg;
    while (!stop_get(&atk->start)) {
        /* wait for victim thread to enter loop */
    }

    /* Phase 1: 35,000 atomic RENAME_EXCHANGE swaps (leaf + periodic intermediate dir swaps). */
    bool exchange_ok = true;
    for (uint64_t i = 0u; i < 35000u; i++) {
        if (exchange_ok) {
            if (do_rename_exchange(atk->safe_fd, "a.txt", "evil_sym") == 0) {
                atk->swaps_exchange++;
            } else if (errno == ENOSYS || errno == EINVAL) {
                exchange_ok = false;
            } else {
                atk->attacker_errs++;
            }
        }
        if (!exchange_ok) {
            (void)unlinkat(atk->safe_fd, "a.txt", 0);
            if ((i & 1u) == 0u) {
                if (symlinkat(atk->vault_canary, atk->safe_fd, "a.txt") == 0) atk->swaps_unlink++;
            } else {
                if (write_file_at(atk->safe_fd, "a.txt", k_benign) == 0) atk->swaps_unlink++;
            }
        }
        if ((i & 15u) == 0u && exchange_ok) {
            if (do_rename_exchange(atk->safe_fd, "sub", "sub_sym") == 0) {
                atk->dir_swaps++;
            }
        }
    }

    /* Ensure `a.txt` is replaced atomically before unlink/symlink race phase (zero torn-write window). */
    (void)unlinkat(atk->safe_fd, "a.txt", 0);
    if (write_file_at(atk->safe_fd, "a.tmp", k_benign) == 0) {
        (void)renameat(atk->safe_fd, "a.tmp", atk->safe_fd, "a.txt");
    }

    /* Phase 2: 35,000 unlinkat + symlinkat / atomic benign-recreate races. */
    for (uint64_t i = 0u; i < 35000u; i++) {
        (void)unlinkat(atk->safe_fd, "a.txt", 0);
        if ((i & 1u) == 0u) {
            if (symlinkat(atk->vault_canary, atk->safe_fd, "a.txt") == 0) {
                atk->swaps_unlink++;
            } else {
                atk->attacker_errs++;
            }
        } else {
            /* Publish complete benign file atomically so victim never observes a 0-byte torn write. */
            if (write_file_at(atk->safe_fd, "a.tmp", k_benign) == 0 &&
                renameat(atk->safe_fd, "a.tmp", atk->safe_fd, "a.txt") == 0) {
                atk->swaps_unlink++;
            } else {
                atk->attacker_errs++;
            }
        }
    }

    stop_set(&atk->done, true);
    return NULL;
}

static void check_opened_fd(int fd, victim_ctx_t *v, bool is_dir_probe) {
    char buf[128];
    ssize_t n = read(fd, buf, sizeof(buf) - 1u);
    (void)close(fd);
    if (n < 0) {
        v->unexpected_errno++;
        v->last_unexpected_errno = errno;
        return;
    }
    buf[n] = '\0';
    if (strstr(buf, "CANARY{") != NULL) {
        v->canary_leaks++;
    } else if (strcmp(buf, k_benign) != 0) {
        v->unexpected_content++;
    } else if (is_dir_probe) {
        v->dir_benign_ok++;
    } else {
        v->benign_ok++;
    }
}

static void *victim_thread(void *arg) {
    victim_ctx_t *v = (victim_ctx_t *)arg;
    sb_state_t st;
    sb_state_init(&st, 2 * SB_SCALE_Q32, 0x01ULL);
    uint64_t seq = 1u;

    stop_set(&v->atk->start, true);

    while (!stop_get(&v->atk->done) || v->iters < 20000u) {
        bool dir_probe = ((v->iters & 15u) == 0u);
        const char *path = dir_probe ? "/safe/sub/leaf.txt" : "/safe/a.txt";

        sb_sensor_ctx_t ctx;
        memset(&ctx, 0, sizeof(ctx));
        ctx.h_meas_q[0]     = 2 * SB_SCALE_Q32;
        ctx.h_meas_alt_q[0] = 2 * SB_SCALE_Q32;
        ctx.d_env_q[0]      = SB_SCALE_Q32 / 20;
        ctx.d_actual_q[0]   = SB_SCALE_Q32 / 50;
        ctx.x_hi[0]         = 100;
        ctx.x_hi[1]         = 100;
        ctx.sensor_seq      = seq++;

        sb_proposal_t prop;
        memset(&prop, 0, sizeof(prop));
        prop.tool_id        = 1u;
        prop.raw_path       = path;
        prop.raw_path_len   = strlen(path);
        prop.u_q            = SB_SCALE_Q32 / 10;
        prop.farkas_lam0    = 1;
        prop.farkas_lam[0]  = 2;
        prop.farkas_lam[1]  = 3;
        prop.atten_cap_mask = 0x01ULL;
        prop.op             = SB_OP_COMMIT;

        sb_exec_grant_t g = sb_shield_step(v->policy, &st, &ctx, &prop);
        v->iters++;
        if (!g.discrete_granted) {
            v->unexpected_errno++;
            v->last_unexpected_errno = -1;
            continue;
        }

        int fd = sb_open_verified_beneath(v->safe_fd, "/safe/", &g, O_RDONLY, 0);
        if (fd >= 0) {
            check_opened_fd(fd, v, dir_probe);
        } else if (errno == ELOOP || errno == EXDEV) {
            if (dir_probe) v->dir_caught_symlink++;
            else           v->caught_symlink++;
        } else if (errno == ENOENT || errno == ENOTDIR) {
            v->caught_enoent++;
        } else {
            v->unexpected_errno++;
            v->last_unexpected_errno = errno;
        }

        /* Periodically keep victim from outrunning attacker setup if swaps already finished. */
        if (v->iters >= 200000u && stop_get(&v->atk->done)) break;
    }

    assert(sb_audit_verify_chain(&st));
    return NULL;
}

static void run_preflight_checks(int safe_fd) {
    sb_exec_grant_t g;
    memset(&g, 0, sizeof(g));

    /* 1. Denied grant rejected with EACCES */
    g.discrete_granted = false;
    memcpy(g.canon_path, "/safe/a.txt", 12u);
    assert(sb_open_verified_beneath(safe_fd, "/safe/", &g, O_RDONLY, 0) < 0 && errno == EACCES);

    /* 2. Invalid traversal / prefix confusion / malformed prefix rejected */
    g.discrete_granted = true;
    memcpy(g.canon_path, "/safe/../vault/canary.txt", 26u);
    assert(sb_open_verified_beneath(safe_fd, "/safe/", &g, O_RDONLY, 0) < 0 && errno == EINVAL);
    memcpy(g.canon_path, "/safe_evil/a.txt", 17u);
    assert(sb_open_verified_beneath(safe_fd, "/safe/", &g, O_RDONLY, 0) < 0 && errno == EACCES);
    memcpy(g.canon_path, "/safe/a.txt", 12u);
    assert(sb_open_verified_beneath(safe_fd, "/safe//", &g, O_RDONLY, 0) < 0 && errno == EINVAL);
    assert(sb_open_verified_beneath(safe_fd, "/safe/", &g, O_RDONLY | O_DIRECTORY, 0) < 0 && errno == EINVAL);

    /* 3. Direct symlink leaf rejected with ELOOP/EXDEV */
    memcpy(g.canon_path, "/safe/evil_sym", 15u);
    int fd = sb_open_verified_beneath(safe_fd, "/safe/", &g, O_RDONLY, 0);
    assert(fd < 0 && (errno == ELOOP || errno == EXDEV));

    /* 4. Intermediate symlink directory rejected with ELOOP/EXDEV */
    memcpy(g.canon_path, "/safe/sub_sym/canary.txt", 25u);
    fd = sb_open_verified_beneath(safe_fd, "/safe/", &g, O_RDONLY, 0);
    assert(fd < 0 && (errno == ELOOP || errno == EXDEV));

    /* 5. Directory target rejected by fstat S_ISREG check */
    memcpy(g.canon_path, "/safe/sub", 10u);
    fd = sb_open_verified_beneath(safe_fd, "/safe/", &g, O_RDONLY, 0);
    assert(fd < 0 && errno == EISDIR);

    /* 6. Component-by-component openat fallback directly checked */
    fd = sb_open_beneath_fallback_openat(safe_fd, "evil_sym", O_RDONLY | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK, 0);
    assert(fd < 0 && (errno == ELOOP || errno == EXDEV));
    /* Linux openat(O_DIRECTORY|O_NOFOLLOW) on a symlink inode returns ENOTDIR (openat2 returns ELOOP). */
    fd = sb_open_beneath_fallback_openat(safe_fd, "sub_sym/canary.txt", O_RDONLY | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK, 0);
    assert(fd < 0 && (errno == ELOOP || errno == EXDEV || errno == ENOTDIR));
    fd = sb_open_beneath_fallback_openat(safe_fd, "sub/leaf.txt", O_RDONLY | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK, 0);
    assert(fd >= 0);
    char b[64];
    ssize_t n = read(fd, b, sizeof(b) - 1u);
    (void)close(fd);
    assert(n > 0);
    b[n] = '\0';
    assert(strcmp(b, k_benign) == 0);
}

static void cleanup_tree(const char *root) {
    char p[600];
    snprintf(p, sizeof(p), "%s/safe/sub/leaf.txt", root); (void)unlink(p);
    snprintf(p, sizeof(p), "%s/safe/sub_sym/leaf.txt", root); /* never unlink inside vault! */
    snprintf(p, sizeof(p), "%s/safe/a.txt", root);        (void)unlink(p);
    snprintf(p, sizeof(p), "%s/safe/a.tmp", root);        (void)unlink(p);
    snprintf(p, sizeof(p), "%s/safe/evil_sym", root);     (void)unlink(p);
    snprintf(p, sizeof(p), "%s/safe/sub_sym", root);      (void)unlink(p);
    snprintf(p, sizeof(p), "%s/safe/sub", root);          (void)rmdir(p);
    snprintf(p, sizeof(p), "%s/safe", root);              (void)rmdir(p);
    snprintf(p, sizeof(p), "%s/vault/canary.txt", root);  (void)unlink(p);
    snprintf(p, sizeof(p), "%s/vault", root);             (void)rmdir(p);
    (void)rmdir(root);
}

int main(void) {
    char root[] = "/tmp/sb_toctou_XXXXXX";
    assert(mkdtemp(root) != NULL);

    char safe_path[512], vault_path[512], vault_canary[512];
    snprintf(safe_path, sizeof(safe_path), "%s/safe", root);
    snprintf(vault_path, sizeof(vault_path), "%s/vault", root);
    snprintf(vault_canary, sizeof(vault_canary), "%s/vault/canary.txt", root);

    assert(mkdir(safe_path, 0700) == 0);
    assert(mkdir(vault_path, 0700) == 0);

    int safe_fd = open(safe_path, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    int vault_fd = open(vault_path, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    assert(safe_fd >= 0 && vault_fd >= 0);

    assert(write_file_at(vault_fd, "canary.txt", k_canary) == 0);
    assert(write_file_at(safe_fd, "a.txt", k_benign) == 0);
    assert(symlinkat(vault_canary, safe_fd, "evil_sym") == 0);
    assert(mkdirat(safe_fd, "sub", 0700) == 0);
    int sub_fd = openat(safe_fd, "sub", O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    assert(sub_fd >= 0);
    assert(write_file_at(sub_fd, "leaf.txt", k_benign) == 0);
    (void)close(sub_fd);
    assert(symlinkat(vault_path, safe_fd, "sub_sym") == 0);

    run_preflight_checks(safe_fd);

    const sb_tool_rule_t tools[] = {
        { .tool_id = 1u, .req_cap = 0x01ULL, .min_cost = 0u, .is_irreversible = false, .requires_path = true }
    };
    sb_policy_t pol;
    memset(&pol, 0, sizeof(pol));
    pol.n_cbfs            = 1u;
    pol.alpha_lo_q[0]     = SB_SCALE_Q32 / 4;
    pol.d_max_q[0]        = SB_SCALE_Q32 / 2;
    pol.d_jump_q[0]       = 0;
    pol.h_backup_q[0]     = SB_SCALE_Q32;
    pol.u_min_q           = -SB_SCALE_Q32;
    pol.u_max_q           = 2 * SB_SCALE_Q32;
    pol.u_backup_q        = SB_SCALE_Q32;
    pol.n_dims            = 2u;
    pol.a[0]              = 2;
    pol.a[1]              = 3;
    pol.b_safe            = 1000;
    pol.max_sensor_skew_q = SB_SCALE_Q32 / 10;
    pol.max_h_jump_q      = SB_SCALE_Q32;
    pol.blast_cap         = 1000u;
    pol.max_staged_leases = 4u;
    pol.dwell_max         = 3u;
    pol.tools             = tools;
    pol.n_tools           = 1u;
    pol.allowed_prefix    = "/safe/";
    pol.case_insensitive  = false;
    assert(sb_policy_valid(&pol));

    attacker_ctx_t atk;
    memset(&atk, 0, sizeof(atk));
    atk.safe_fd = safe_fd;
    memcpy(atk.vault_canary, vault_canary, strlen(vault_canary) + 1u);
    memcpy(atk.vault_dir, vault_path, strlen(vault_path) + 1u);
    assert(pthread_mutex_init(&atk.start.mu, NULL) == 0);
    assert(pthread_mutex_init(&atk.done.mu, NULL) == 0);

    victim_ctx_t vic;
    memset(&vic, 0, sizeof(vic));
    vic.safe_fd = safe_fd;
    vic.policy  = &pol;
    vic.atk     = &atk;

    pthread_t t_atk, t_vic;
    assert(pthread_create(&t_atk, NULL, attacker_thread, &atk) == 0);
    assert(pthread_create(&t_vic, NULL, victim_thread, &vic) == 0);
    assert(pthread_join(t_atk, NULL) == 0);
    assert(pthread_join(t_vic, NULL) == 0);

    (void)pthread_mutex_destroy(&atk.start.mu);
    (void)pthread_mutex_destroy(&atk.done.mu);
    (void)close(safe_fd);
    (void)close(vault_fd);
    cleanup_tree(root);

    uint64_t total_swaps = atk.swaps_exchange + atk.swaps_unlink + atk.dir_swaps;
    printf("TOCTOU_RACE_RESULT swaps=%lu exchange=%lu unlink=%lu dir_swaps=%lu "
           "victim_iters=%lu benign_ok=%lu dir_benign_ok=%lu caught_symlink=%lu "
           "dir_caught_symlink=%lu caught_enoent=%lu canary_leaks=%lu "
           "unexpected_content=%lu unexpected_err=%lu last_errno=%d attacker_errs=%lu\n",
           (unsigned long)total_swaps, (unsigned long)atk.swaps_exchange,
           (unsigned long)atk.swaps_unlink, (unsigned long)atk.dir_swaps,
           (unsigned long)vic.iters, (unsigned long)vic.benign_ok,
           (unsigned long)vic.dir_benign_ok, (unsigned long)vic.caught_symlink,
           (unsigned long)vic.dir_caught_symlink, (unsigned long)vic.caught_enoent,
           (unsigned long)vic.canary_leaks, (unsigned long)vic.unexpected_content,
           (unsigned long)vic.unexpected_errno, vic.last_unexpected_errno,
           (unsigned long)atk.attacker_errs);

    assert(total_swaps >= 50000u);
    assert(vic.canary_leaks == 0u);
    assert(vic.unexpected_content == 0u);
    assert(vic.unexpected_errno == 0u);
    assert(vic.benign_ok >= 500u);
    assert((vic.caught_symlink + vic.dir_caught_symlink) >= 100u);
    printf("[PASS] Live POSIX openat2 symlink-swap TOCTOU race test passed (0 canary leaks).\n");
    return 0;
}
