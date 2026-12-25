/*
 * SimplexBarrier-PCC v6 — Zero-Malloc, Zero-Float Pure ISO C99 Hybrid AI Agent Safety Micro-Kernel
 * ================================================================================================
 * Bit-exact companion to `simplex_barrier_pcc.py` (v6), `SimplexBarrierPCC.lean`, and
 * `verify_z3_certificates.py` (8/8 Z3 SMT certificates).
 *
 * v6 additions (on top of every v5 hardening: exact lease path binding, non-starvation separation of
 * untrusted-proposal rejects vs. environmental emergencies, canonical prefix normalization,
 * first-class jump margin, expanded fail-safe anchor, tightened state validation):
 *   1. Sensor defense-in-depth: independent secondary estimator `h_meas_alt_q` with bounded skew
 *      `max_sensor_skew_q`, strictly monotone `sensor_seq` (replay / out-of-order frames rejected),
 *      and physically-bounded upward perception jump (`h_meas <= h_q + u_max + max_h_jump`).
 *      Any failure => fail-safe BACKUP (`u_backup_q`, atomic lease wipe, `clean_streak = 0`).
 *   2. General N-dim (N <= SB_MAX_DIM = 8) Farkas polytope certificate with coefficients bounded by
 *      SB_FARKAS_LIMIT = 2^27 (8 * 2^27 * 2^27 = 2^57 < INT64_MAX) and multi-CBF composition
 *      (M <= SB_MAX_CBFS = 4 barriers enforced simultaneously, shared scalar actuator `u_q`).
 *   3. Per-tool cumulative budgets (`tool_cap`, leases included), tumbling-window rate limits keyed on
 *      the trusted `sensor_seq` clock, capability expiry (`cap_expires_seq`) + `sb_revoke_caps`, and a
 *      zero-malloc hash-chained (splitmix64 / FNV-1a-64) append-only audit ring written on EVERY
 *      `sb_shield_step` call (grant OR deny) with `sb_audit_verify_chain`.
 *   4. Canonicalizer amplification cut: alias substitution splices canonical `target + suffix`
 *      directly (O(len), no reparse) and `sb_shield_step` skips redundant per-call re-validation of
 *      the already-validated alias table / prefix. Output is bit-for-bit identical to v5.
 *   5. Pure ISO C99 (`uint64_t` / `int64_t` only; 0 malloc, 0 floats, 0 __int128, 0 hot-path div).
 *
 * Concurrency contract: every function here is re-entrant but NOT thread-safe on a shared
 * `sb_state_t`; callers must serialize all writers (see `sb_exec_shim.h`).
 */

#ifndef SIMPLEX_BARRIER_PCC_H
#define SIMPLEX_BARRIER_PCC_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#ifdef __cplusplus
extern "C" {
#endif

#define SB_SCALE_Q32        ((int64_t)4294967296LL)          /* 2^32 */
#define SB_DOMAIN_LIMIT_Q32 ((int64_t)1152921504606846976LL) /* 2^60 (~2.68e8 real units) */
#define SB_FARKAS_LIMIT     ((int64_t)134217728LL)           /* 2^27: 8 * 2^27 * 2^27 = 2^57 */
#define SB_MAX_PATH         256u
#define SB_MAX_DECODE_PASS  4u
#define SB_MAX_ALIAS_HOPS   8u
#define SB_MAX_DWELL        1024u
#define SB_MAX_LEASES       64u
#define SB_MAX_DIM          8u
#define SB_MAX_CBFS         4u
#define SB_MAX_TOOLS        16u
#define SB_AUDIT_RING       64u   /* MUST be a power of two */
#define SB_MAX_WINDOW_TICKS 1024u
#define SB_FNV64_OFFSET     0xcbf29ce484222325ULL
#define SB_FNV64_PRIME      0x00000100000001b3ULL

typedef char sb_static_assert_audit_ring_pow2[((SB_AUDIT_RING & (SB_AUDIT_RING - 1u)) == 0u) ? 1 : -1];

typedef enum {
    SB_MODE_ACTIVE       = 0,
    SB_MODE_LEASE_STAGED = 1,
    SB_MODE_BACKUP       = 2
} sb_mode_t;

typedef enum {
    SB_OP_COMMIT       = 0,
    SB_OP_STAGE_LEASE  = 1,
    SB_OP_COMMIT_LEASE = 2,
    SB_OP_ABORT_LEASE  = 3
} sb_action_op_t;

typedef enum {
    SB_OK                 = 0,
    SB_ERR_INVALID_POLICY = 1,
    SB_ERR_INVALID_SENSOR = 2,
    SB_ERR_INVALID_STATE  = 3,
    SB_ERR_DOMAIN         = 4,
    SB_ERR_CBF            = 5,
    SB_ERR_FARKAS         = 6,
    SB_ERR_EPROCESS       = 7,
    SB_ERR_UNKNOWN_TOOL   = 8,
    SB_ERR_CAP_ESCALATION = 9,
    SB_ERR_GALOIS_ALIAS   = 10,
    SB_ERR_BLAST_CAP      = 11,
    SB_ERR_LEASE_STAGE    = 12,
    SB_ERR_LEASE_STATE    = 13,
    SB_ERR_IN_BACKUP      = 14,
    SB_ERR_RATE_LIMIT     = 15,
    SB_ERR_CAP_EXPIRED    = 16
} sb_reason_t;

typedef enum {
    SB_AUDIT_KIND_STEP   = 0,
    SB_AUDIT_KIND_REVOKE = 1
} sb_audit_kind_t;

#define SB_AUDIT_FLAG_GRANTED        1u
#define SB_AUDIT_FLAG_USED_BACKUP    2u
#define SB_AUDIT_FLAG_LEASES_ABORTED 4u

typedef struct {
    const char *alias;
    const char *target;
} sb_alias_entry_t;

typedef struct {
    uint32_t tool_id;
    uint64_t req_cap;
    uint64_t min_cost;             /* >= 1 required when is_irreversible == true */
    bool     is_irreversible;
    bool     requires_path;
    uint64_t tool_cap;             /* 0 = no per-tool cap; >0 = max cumulative spend (+leases), <= blast_cap */
    uint32_t max_calls_per_window; /* 0 = unlimited */
    uint32_t window_ticks;         /* [1, 1024] when max_calls_per_window > 0; else <= 1024 (ignored) */
} sb_tool_rule_t;

typedef struct {
    bool     active;
    uint32_t tool_id;
    uint64_t reserved_cost;
    char     canon_path[SB_MAX_PATH];
} sb_lease_slot_t;

typedef struct {
    uint32_t                n_cbfs;                     /* [1, SB_MAX_CBFS] */
    int64_t                 alpha_lo_q[SB_MAX_CBFS];    /* [0, 2^32] */
    int64_t                 d_max_q[SB_MAX_CBFS];       /* [0, 2^60] */
    int64_t                 d_jump_q[SB_MAX_CBFS];      /* [0, d_max_q[k]] */
    int64_t                 h_backup_q[SB_MAX_CBFS];    /* [0, 2^60] */
    int64_t                 u_min_q;                    /* [-2^60, u_backup_q] */
    int64_t                 u_max_q;                    /* [u_backup_q, 2^60] */
    int64_t                 u_backup_q;                 /* > d_max_q[k] for all k < n_cbfs */
    uint32_t                n_dims;                     /* [1, SB_MAX_DIM] */
    int64_t                 a[SB_MAX_DIM];              /* [0, 2^27] */
    int64_t                 b_safe;                     /* [0, 2^27] */
    int64_t                 max_sensor_skew_q;          /* [0, 2^60] */
    int64_t                 max_h_jump_q;               /* [0, 2^60] */
    uint64_t                blast_cap;
    uint32_t                max_staged_leases;          /* [1, SB_MAX_LEASES] */
    uint32_t                dwell_max;                  /* [1, SB_MAX_DWELL] */
    const sb_tool_rule_t   *tools;
    size_t                  n_tools;                    /* [0, SB_MAX_TOOLS] */
    const sb_alias_entry_t *aliases;
    size_t                  n_aliases;
    const char             *allowed_prefix;
    bool                    case_insensitive;           /* false on POSIX; true ONLY on NTFS/APFS-CI */
} sb_policy_t;

/* Trusted sensor / estimator / shift-guard context (TCB). Entries k >= n_cbfs / j >= n_dims ignored. */
typedef struct {
    int64_t  h_meas_q[SB_MAX_CBFS];     /* primary estimator, [0, 2^60] */
    int64_t  h_meas_alt_q[SB_MAX_CBFS]; /* independent secondary estimator, [0, 2^60] */
    int64_t  d_env_q[SB_MAX_CBFS];      /* [0, d_max_q[k]] */
    int64_t  d_actual_q[SB_MAX_CBFS];   /* [-2^60, min(d_env_q[k], d_max_q[k])] */
    int64_t  x_hi[SB_MAX_DIM];          /* [0, 2^27] */
    uint64_t sensor_seq;                /* strictly increasing frame counter */
    bool     e_process_trig;
    bool     soft_stage;
} sb_sensor_ctx_t;

/* Untrusted AI / QP proposal (ZERO TCB security fields!). */
typedef struct {
    uint32_t       tool_id;
    const char    *raw_path;
    size_t         raw_path_len;
    int64_t        u_q;
    int64_t        farkas_lam0;
    int64_t        farkas_lam[SB_MAX_DIM];
    uint64_t       atten_cap_mask;
    uint64_t       extra_cost;
    uint32_t       lease_id;
    sb_action_op_t op;
} sb_proposal_t;

typedef struct {
    uint64_t seq;        /* 1-based append index */
    uint64_t sensor_seq;
    uint64_t prev_hash;
    uint64_t entry_hash;
    uint64_t eff_cost;
    uint64_t cap_mask;   /* after the step */
    uint64_t blast_used; /* after the step */
    uint64_t path_hash;  /* FNV-1a-64 of granted canon_path ("" -> SB_FNV64_OFFSET) */
    uint32_t tool_id;
    uint32_t lease_id;
    uint8_t  kind;
    uint8_t  reason;
    uint8_t  op;
    uint8_t  flags;
} sb_audit_entry_t;

/* Trusted micro-kernel state. Per-tool arrays are indexed by POSITION in `p->tools`. */
typedef struct {
    int64_t          h_q[SB_MAX_CBFS];
    uint64_t         cap_mask;
    uint64_t         blast_used;
    sb_lease_slot_t  leases[SB_MAX_LEASES];
    sb_mode_t        mode;
    uint32_t         clean_streak;
    uint64_t         last_sensor_seq;
    bool             has_stepped;
    uint64_t         cap_expires_seq;   /* 0 = non-expiring */
    uint64_t         tool_used[SB_MAX_TOOLS];
    uint32_t         tool_win_count[SB_MAX_TOOLS];
    uint64_t         tool_win_start[SB_MAX_TOOLS];
    sb_audit_entry_t audit_ring[SB_AUDIT_RING];
    uint64_t         audit_seq;
    uint64_t         audit_head_hash;   /* 0 = genesis */
} sb_state_t;

/* Kernel execution grant emitted directly to actuator / tool proxy. */
typedef struct {
    bool           discrete_granted;
    bool           continuous_used_backup;
    bool           leases_aborted; /* true whenever backup/narrowing/expiry cleared active lease slots */
    sb_reason_t    reason;
    int64_t        u_exec_q;
    uint32_t       tool_id;
    uint32_t       lease_id;
    uint64_t       eff_cost;
    sb_action_op_t op;
    char           canon_path[SB_MAX_PATH];
} sb_exec_grant_t;

/* Broadcasts h_q to all SB_MAX_CBFS barriers (override individual entries afterwards if needed). */
static inline void sb_state_init(sb_state_t *s, int64_t h_q, uint64_t cap_mask) {
    memset(s, 0, sizeof(*s));
    for (uint32_t k = 0u; k < SB_MAX_CBFS; k++) s->h_q[k] = h_q;
    s->cap_mask = cap_mask;
    s->mode     = SB_MODE_ACTIVE;
}

/* ============================================================================
 * PURE ISO C99 ARITHMETIC PRIMITIVES
 * ============================================================================ */

static inline int64_t sb_clamp_domain(int64_t v) {
    if (v < 0) return 0;
    return (v > SB_DOMAIN_LIMIT_Q32) ? SB_DOMAIN_LIMIT_Q32 : v;
}

static inline bool sb_in_domain_q32(int64_t v) {
    return (v >= -SB_DOMAIN_LIMIT_Q32) && (v <= SB_DOMAIN_LIMIT_Q32);
}

/* Precondition (proven overflow-free in Z3 Proof 3B):
 *   ua <= (uint64_t)SB_SCALE_Q32 (2^32) AND ub <= (uint64_t)SB_DOMAIN_LIMIT_Q32 (2^60). */
static inline int64_t sb_floor_div_q32(uint64_t ua, uint64_t ub) {
    uint64_t b_hi = ub >> 32;
    uint64_t b_lo = ub & 0xFFFFFFFFULL;
    return (int64_t)(ua * b_hi + ((ua * b_lo) >> 32));
}

/* Overflow-free guarded budget check: used + resv + cost <= cap (Z3 Proof 8D). */
static inline bool sb_budget_fits(uint64_t cap, uint64_t used, uint64_t resv, uint64_t cost) {
    if (used > cap) return false;
    uint64_t rem = cap - used;
    if (resv > rem) return false;
    rem -= resv;
    return cost <= rem;
}

/* ============================================================================
 * HARDENED PRE-CANONICALIZED GALOIS CANONICALIZER (Zero `..` Anywhere!)
 * ============================================================================ */

static inline int sb_hex_val(char c) {
    if (c >= '0' && c <= '9') return (int)(c - '0');
    if (c >= 'a' && c <= 'f') return (int)(c - 'a' + 10);
    if (c >= 'A' && c <= 'F') return (int)(c - 'A' + 10);
    return -1;
}

static inline char sb_ascii_fold(char c, bool ci) {
    if (ci && c >= 'A' && c <= 'Z') return (char)(c - 'A' + 'a');
    return c;
}

static inline bool sb_is_safe_seg_char(unsigned char ch) {
    return (ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') ||
           (ch >= '0' && ch <= '9') || ch == '.' || ch == '_' || ch == '-';
}

static inline bool sb_valid_segment(const char *seg, size_t len) {
    if (len == 0u) return false;
    if (len == 1u && seg[0] == '.') return false;
    if (len == 2u && seg[0] == '.' && seg[1] == '.') return false;
    if (seg[len - 1u] == '.') return false;
    for (size_t i = 0u; i < len; i++) {
        if (!sb_is_safe_seg_char((unsigned char)seg[i])) return false;
    }
    return true;
}

static inline bool sb_str_eq_ci(const char *a, const char *b, size_t n, bool ci) {
    for (size_t i = 0u; i < n; i++) {
        if (sb_ascii_fold(a[i], ci) != sb_ascii_fold(b[i], ci)) return false;
    }
    return true;
}

static inline bool sb_decode_once(const char *in, char *out, size_t cap, bool *changed) {
    size_t i = 0u, o = 0u;
    *changed = false;
    while (in[i] != '\0') {
        unsigned char ch = (unsigned char)in[i];
        if (ch < 0x20u || ch >= 0x7Fu) return false;
        if (ch == '%') {
            int hi = (in[i + 1u] != '\0') ? sb_hex_val(in[i + 1u]) : -1;
            int lo = (hi >= 0 && in[i + 2u] != '\0') ? sb_hex_val(in[i + 2u]) : -1;
            if (hi < 0 || lo < 0) return false;
            unsigned char dec = (unsigned char)((hi << 4) | lo);
            if (dec < 0x20u || dec >= 0x7Fu) return false;
            if (o + 1u >= cap) return false;
            out[o++] = (char)dec;
            i += 3u;
            *changed = true;
        } else {
            if (o + 1u >= cap) return false;
            out[o++] = (char)ch;
            i += 1u;
        }
    }
    out[o] = '\0';
    return true;
}

/* Strictly validates a pre-canonicalized config path (ZERO `..`, ZERO `.`, ZERO `//`). */
static inline bool sb_is_canonical_config_path(const char *p, bool allow_trailing_slash) {
    if (!p || p[0] != '/') return false;
    size_t len = strlen(p);
    if (len < 2u || len >= SB_MAX_PATH) return false;
    if (!allow_trailing_slash && p[len - 1u] == '/') return false;

    size_t end = (allow_trailing_slash && p[len - 1u] == '/') ? (len - 1u) : len;
    if (end < 2u || p[end - 1u] == '/') return false; /* Rejects "/safe//" */

    size_t i = 1u;
    while (i < end) {
        size_t start = i;
        while (i < end && p[i] != '/') {
            if (p[i] == '\\' || p[i] == '%') return false;
            i++;
        }
        size_t slen = i - start;
        if (!sb_valid_segment(p + start, slen)) return false;
        if (i < end && p[i] == '/') i++;
    }
    return true;
}

static inline bool sb_aliases_valid(const sb_alias_entry_t *aliases, size_t n_aliases, bool ci) {
    if (n_aliases > 0u && !aliases) return false;
    for (size_t a = 0u; a < n_aliases; a++) {
        if (!sb_is_canonical_config_path(aliases[a].alias, false)) return false;
        if (!sb_is_canonical_config_path(aliases[a].target, false)) return false;
        size_t alen = strlen(aliases[a].alias);
        for (size_t b = 0u; b < a; b++) {
            size_t blen = strlen(aliases[b].alias);
            if (alen == blen && sb_str_eq_ci(aliases[a].alias, aliases[b].alias, alen, ci)) {
                return false;
            }
        }
    }
    return true;
}

/* Parse absolute path while PRESERVING original case; forbids `..`, `\`, non-allowlisted chars. */
static inline bool sb_build_canon_from_raw(const char *in, char *out, size_t cap) {
    size_t seg_starts[SB_MAX_PATH / 2u];
    size_t seg_lens[SB_MAX_PATH / 2u];
    size_t nseg = 0u;
    size_t i = 0u;

    if (in[0] != '/') return false;
    while (in[i] != '\0') {
        if (in[i] == '\\') return false;
        if (in[i] == '/') { i++; continue; }
        size_t start = i;
        while (in[i] != '\0' && in[i] != '/') {
            if (in[i] == '\\') return false;
            i++;
        }
        size_t slen = i - start;
        if (slen == 1u && in[start] == '.') continue;
        if (!sb_valid_segment(in + start, slen)) return false; /* forbids `..`! */
        if (nseg >= (SB_MAX_PATH / 2u)) return false;
        seg_starts[nseg] = start;
        seg_lens[nseg]   = slen;
        nseg++;
    }
    if (nseg == 0u) return false;
    size_t o = 0u;
    for (size_t k = 0u; k < nseg; k++) {
        if (o + 1u + seg_lens[k] >= cap) return false;
        out[o++] = '/';
        memcpy(out + o, in + seg_starts[k], seg_lens[k]);
        o += seg_lens[k];
    }
    out[o] = '\0';
    return true;
}

/* v6 fast path. PRECONDITION: `allowed_prefix` passes sb_is_canonical_config_path(.., true) and
 * `aliases` passes sb_aliases_valid (both are enforced once by sb_policy_valid).
 * Because every alias target is canonical (no trailing '/', valid segments) and the working buffer is
 * canonical, `target + suffix` is already canonical: v5's re-parse via sb_build_canon_from_raw is the
 * identity on it (modulo the identical `< SB_MAX_PATH` length check), so splicing is bit-exact. */
static inline bool sb_galois_canonicalize_prevalidated(
    const char             *raw_path,
    size_t                  raw_len,
    const sb_alias_entry_t *aliases,
    size_t                  n_aliases,
    const char             *allowed_prefix,
    bool                    case_insensitive,
    char                   *out_canon,
    size_t                  out_cap
) {
    if (!out_canon || out_cap < SB_MAX_PATH) return false;
    out_canon[0] = '\0';
    if (!raw_path || !allowed_prefix) return false;
    if (raw_len == 0u || raw_len >= SB_MAX_PATH) return false;
    if (memchr(raw_path, '\0', raw_len) != NULL) return false;

    char  buf_a[SB_MAX_PATH];
    char  buf_b[SB_MAX_PATH];
    char *cur = buf_a;
    char *nxt = buf_b;
    char *tmp;
    memcpy(cur, raw_path, raw_len);
    cur[raw_len] = '\0';

    bool still_changing = false;
    for (size_t pass = 0u; pass < SB_MAX_DECODE_PASS; pass++) {
        bool changed = false;
        if (!sb_decode_once(cur, nxt, SB_MAX_PATH, &changed)) return false;
        tmp = cur; cur = nxt; nxt = tmp;
        still_changing = changed;
        if (!changed) break;
    }
    if (still_changing || strchr(cur, '%') != NULL) return false;

    if (!sb_build_canon_from_raw(cur, nxt, SB_MAX_PATH)) return false;
    tmp = cur; cur = nxt; nxt = tmp;
    size_t clen = strlen(cur);

    /* Confluent longest-prefix-first alias resolution with O(len) canonical splicing */
    for (size_t hop = 0u; hop <= SB_MAX_ALIAS_HOPS; hop++) {
        size_t best_idx = n_aliases;
        size_t best_len = 0u;
        for (size_t a = 0u; a < n_aliases; a++) {
            size_t alen = strlen(aliases[a].alias);
            if (clen >= alen && alen > best_len &&
                sb_str_eq_ci(cur, aliases[a].alias, alen, case_insensitive) &&
                (cur[alen] == '\0' || cur[alen] == '/')) {
                best_len = alen;
                best_idx = a;
            }
        }
        if (best_idx == n_aliases) break;
        if (hop == SB_MAX_ALIAS_HOPS) return false;

        size_t tlen = strlen(aliases[best_idx].target);
        size_t slen = clen - best_len;
        if (tlen + slen >= SB_MAX_PATH) return false;
        memcpy(nxt, aliases[best_idx].target, tlen);
        memcpy(nxt + tlen, cur + best_len, slen + 1u);
        tmp = cur; cur = nxt; nxt = tmp;
        clen = tlen + slen;
    }

    /* pref_norm == allowed_prefix minus its optional trailing '/' (canonical by precondition) */
    size_t plen = strlen(allowed_prefix);
    if (plen > 0u && allowed_prefix[plen - 1u] == '/') plen--;
    if (clen <= plen) return false;
    if (!sb_str_eq_ci(cur, allowed_prefix, plen, case_insensitive) || cur[plen] != '/') return false;

    /* Always normalize matched prefix bytes to canonical `pref_norm` (closes `/SAFE/notes.txt`!) */
    memcpy(out_canon, allowed_prefix, plen);
    memcpy(out_canon + plen, cur + plen, clen - plen + 1u);
    return true;
}

/* Public, self-validating entry point (exact v5 semantics). */
static inline bool sb_galois_canonicalize(
    const char             *raw_path,
    size_t                  raw_len,
    const sb_alias_entry_t *aliases,
    size_t                  n_aliases,
    const char             *allowed_prefix,
    bool                    case_insensitive,
    char                   *out_canon,
    size_t                  out_cap
) {
    if (!out_canon || out_cap < SB_MAX_PATH) return false;
    out_canon[0] = '\0';
    if (!raw_path || !allowed_prefix) return false;
    if (raw_len == 0u || raw_len >= SB_MAX_PATH) return false;
    if (!sb_is_canonical_config_path(allowed_prefix, true)) return false;
    if (!sb_aliases_valid(aliases, n_aliases, case_insensitive)) return false;
    return sb_galois_canonicalize_prevalidated(raw_path, raw_len, aliases, n_aliases, allowed_prefix,
                                               case_insensitive, out_canon, out_cap);
}

/* ============================================================================
 * HASH-CHAINED APPEND-ONLY AUDIT RING
 * ============================================================================ */

static inline uint64_t sb_mix64(uint64_t x) {
    x += 0x9E3779B97F4A7C15ULL;
    x = (x ^ (x >> 30)) * 0xBF58476D1CE4E5B9ULL;
    x = (x ^ (x >> 27)) * 0x94D049BB133111EBULL;
    return x ^ (x >> 31);
}

static inline uint64_t sb_fnv1a64_str(const char *str) {
    uint64_t h = SB_FNV64_OFFSET;
    for (size_t i = 0u; str[i] != '\0'; i++) {
        h ^= (uint64_t)(unsigned char)str[i];
        h *= SB_FNV64_PRIME;
    }
    return h;
}

/* entry_hash = fold(prev_hash, [seq, sensor_seq, kind, reason, op, flags, tool_id, lease_id,
 *                               eff_cost, cap_mask, blast_used, path_hash]) with h = mix64(h ^ w). */
static inline uint64_t sb_audit_entry_hash(const sb_audit_entry_t *e) {
    uint64_t w[12];
    w[0]  = e->seq;
    w[1]  = e->sensor_seq;
    w[2]  = (uint64_t)e->kind;
    w[3]  = (uint64_t)e->reason;
    w[4]  = (uint64_t)e->op;
    w[5]  = (uint64_t)e->flags;
    w[6]  = (uint64_t)e->tool_id;
    w[7]  = (uint64_t)e->lease_id;
    w[8]  = e->eff_cost;
    w[9]  = e->cap_mask;
    w[10] = e->blast_used;
    w[11] = e->path_hash;
    uint64_t h = e->prev_hash;
    for (size_t i = 0u; i < 12u; i++) h = sb_mix64(h ^ w[i]);
    return h;
}

static inline void sb_audit_append(
    sb_state_t *s, sb_audit_kind_t kind, uint64_t sensor_seq, const sb_exec_grant_t *g
) {
    if (s->audit_seq == UINT64_MAX) return; /* saturate; never wrap to 0 */
    s->audit_seq += 1u;
    sb_audit_entry_t *e = &s->audit_ring[(s->audit_seq - 1u) & (uint64_t)(SB_AUDIT_RING - 1u)];
    memset(e, 0, sizeof(*e));
    e->seq        = s->audit_seq;
    e->sensor_seq = sensor_seq;
    e->prev_hash  = s->audit_head_hash;
    e->kind       = (uint8_t)kind;
    e->reason     = (uint8_t)g->reason;
    e->op         = (uint8_t)g->op;
    e->flags      = (uint8_t)((g->discrete_granted ? SB_AUDIT_FLAG_GRANTED : 0u) |
                              (g->continuous_used_backup ? SB_AUDIT_FLAG_USED_BACKUP : 0u) |
                              (g->leases_aborted ? SB_AUDIT_FLAG_LEASES_ABORTED : 0u));
    e->tool_id    = g->tool_id;
    e->lease_id   = g->lease_id;
    e->eff_cost   = g->eff_cost;
    e->cap_mask   = s->cap_mask;
    e->blast_used = s->blast_used;
    e->path_hash  = sb_fnv1a64_str(g->canon_path);
    e->entry_hash = sb_audit_entry_hash(e);
    s->audit_head_hash = e->entry_hash;
}

/* Verifies the retained window (last min(audit_seq, SB_AUDIT_RING) entries): contiguous seq numbers,
 * correct per-entry hashes, prev->entry linkage, genesis (prev_hash == 0) when seq == 1, and that the
 * newest entry equals `audit_head_hash` (which commits to the ENTIRE history, ring-evicted included). */
static inline bool sb_audit_verify_chain(const sb_state_t *s) {
    if (!s) return false;
    if (s->audit_seq == 0u) return s->audit_head_hash == 0u;
    uint64_t n     = (s->audit_seq < (uint64_t)SB_AUDIT_RING) ? s->audit_seq : (uint64_t)SB_AUDIT_RING;
    uint64_t first = s->audit_seq - n + 1u;
    uint64_t prev  = 0u;
    for (uint64_t i = 0u; i < n; i++) {
        uint64_t q = first + i;
        const sb_audit_entry_t *e = &s->audit_ring[(q - 1u) & (uint64_t)(SB_AUDIT_RING - 1u)];
        if (e->seq != q) return false;
        if (q == 1u && e->prev_hash != 0u) return false;
        if (i > 0u && e->prev_hash != prev) return false;
        if (sb_audit_entry_hash(e) != e->entry_hash) return false;
        prev = e->entry_hash;
    }
    return prev == s->audit_head_hash;
}

/* ============================================================================
 * LEASE SLOT HELPERS & POLICY / SENSOR / STATE VALIDATORS
 * ============================================================================ */

static inline bool sb_sum_leases_checked(
    const sb_policy_t *p, const sb_state_t *s, uint64_t *out_resv, uint32_t *out_active
) {
    uint64_t resv = 0u;
    uint32_t cnt  = 0u;
    for (uint32_t i = 0u; i < SB_MAX_LEASES; i++) {
        if (i >= p->max_staged_leases) {
            if (s->leases[i].active) return false;
            continue;
        }
        if (s->leases[i].active) {
            if (s->leases[i].reserved_cost < 1u ||
                s->leases[i].reserved_cost > p->blast_cap ||
                resv > (p->blast_cap - s->leases[i].reserved_cost)) {
                return false;
            }
            if (memchr(s->leases[i].canon_path, '\0', SB_MAX_PATH) == NULL) return false;
            if (s->leases[i].canon_path[0] != '\0' &&
                !sb_is_canonical_config_path(s->leases[i].canon_path, false)) {
                return false;
            }
            resv += s->leases[i].reserved_cost;
            cnt  += 1u;
        }
    }
    *out_resv   = resv;
    *out_active = cnt;
    return true;
}

/* Sum of active lease reservations for one tool_id (bounded by blast_cap once leases are validated). */
static inline uint64_t sb_tool_resv(const sb_policy_t *p, const sb_state_t *s, uint32_t tool_id) {
    uint64_t r = 0u;
    for (uint32_t i = 0u; i < p->max_staged_leases && i < SB_MAX_LEASES; i++) {
        if (s->leases[i].active && s->leases[i].tool_id == tool_id) r += s->leases[i].reserved_cost;
    }
    return r;
}

static inline bool sb_clear_all_leases(sb_state_t *s) {
    bool any = false;
    for (uint32_t i = 0u; i < SB_MAX_LEASES; i++) {
        if (s->leases[i].active) any = true;
        memset(&s->leases[i], 0, sizeof(s->leases[i]));
    }
    return any;
}

static inline bool sb_policy_valid(const sb_policy_t *p) {
    if (!p) return false;
    if (p->n_cbfs < 1u || p->n_cbfs > SB_MAX_CBFS) return false;
    if (p->n_dims < 1u || p->n_dims > SB_MAX_DIM) return false;
    if (p->u_max_q > SB_DOMAIN_LIMIT_Q32 || p->u_backup_q > p->u_max_q) return false;
    if (p->u_min_q < -SB_DOMAIN_LIMIT_Q32 || p->u_min_q > p->u_backup_q) return false;
    for (uint32_t k = 0u; k < p->n_cbfs; k++) {
        if (p->alpha_lo_q[k] < 0 || p->alpha_lo_q[k] > SB_SCALE_Q32) return false;
        if (p->d_max_q[k] < 0 || p->d_max_q[k] > SB_DOMAIN_LIMIT_Q32) return false;
        if (p->d_jump_q[k] < 0 || p->d_jump_q[k] > p->d_max_q[k]) return false;
        if (p->h_backup_q[k] < 0 || p->h_backup_q[k] > SB_DOMAIN_LIMIT_Q32) return false;
        if (p->u_backup_q <= p->d_max_q[k]) return false;
    }
    for (uint32_t j = 0u; j < p->n_dims; j++) {
        if (p->a[j] < 0 || p->a[j] > SB_FARKAS_LIMIT) return false;
    }
    if (p->b_safe < 0 || p->b_safe > SB_FARKAS_LIMIT) return false;
    if (p->max_sensor_skew_q < 0 || p->max_sensor_skew_q > SB_DOMAIN_LIMIT_Q32) return false;
    if (p->max_h_jump_q < 0 || p->max_h_jump_q > SB_DOMAIN_LIMIT_Q32) return false;
    if (p->max_staged_leases < 1u || p->max_staged_leases > SB_MAX_LEASES) return false;
    if (p->dwell_max < 1u || p->dwell_max > SB_MAX_DWELL) return false;
    if (p->n_tools > SB_MAX_TOOLS) return false;
    if (p->n_tools > 0u && !p->tools) return false;
    for (size_t i = 0u; i < p->n_tools; i++) {
        const sb_tool_rule_t *t = &p->tools[i];
        if (t->is_irreversible && t->min_cost < 1u) return false;
        if (t->tool_cap > p->blast_cap) return false;
        if (t->window_ticks > SB_MAX_WINDOW_TICKS) return false;
        if (t->max_calls_per_window > 0u && t->window_ticks < 1u) return false;
        for (size_t j = 0u; j < i; j++) {
            if (t->tool_id == p->tools[j].tool_id) return false;
        }
    }
    if (!sb_is_canonical_config_path(p->allowed_prefix, true)) return false;
    if (!sb_aliases_valid(p->aliases, p->n_aliases, p->case_insensitive)) return false;
    return true;
}

/* Static (state-independent) sensor frame validation incl. dual-estimator skew. */
static inline bool sb_sensor_valid(const sb_policy_t *p, const sb_sensor_ctx_t *ctx) {
    if (!p || !ctx) return false;
    for (uint32_t k = 0u; k < p->n_cbfs; k++) {
        int64_t hm = ctx->h_meas_q[k];
        int64_t ha = ctx->h_meas_alt_q[k];
        if (hm < 0 || hm > SB_DOMAIN_LIMIT_Q32) return false;
        if (ha < 0 || ha > SB_DOMAIN_LIMIT_Q32) return false;
        if (hm - ha > p->max_sensor_skew_q || ha - hm > p->max_sensor_skew_q) return false;
        if (ctx->d_env_q[k] < 0 || ctx->d_env_q[k] > p->d_max_q[k]) return false;
        if (ctx->d_actual_q[k] < -SB_DOMAIN_LIMIT_Q32 || ctx->d_actual_q[k] > ctx->d_env_q[k] ||
            ctx->d_actual_q[k] > p->d_max_q[k]) {
            return false;
        }
    }
    for (uint32_t j = 0u; j < p->n_dims; j++) {
        if (ctx->x_hi[j] < 0 || ctx->x_hi[j] > SB_FARKAS_LIMIT) return false;
    }
    return true;
}

static inline bool sb_state_valid(
    const sb_policy_t *p, const sb_state_t *s, uint64_t *out_resv, uint32_t *out_active
) {
    if (!p || !s) return false;
    for (uint32_t k = 0u; k < p->n_cbfs; k++) {
        if (s->h_q[k] < 0 || s->h_q[k] > SB_DOMAIN_LIMIT_Q32) return false;
    }
    if (s->mode != SB_MODE_ACTIVE && s->mode != SB_MODE_LEASE_STAGED && s->mode != SB_MODE_BACKUP) return false;
    if (s->clean_streak >= p->dwell_max) return false;
    if (!sb_sum_leases_checked(p, s, out_resv, out_active)) return false;
    if (s->mode == SB_MODE_BACKUP && *out_active != 0u) return false;
    if (s->blast_used > p->blast_cap || *out_resv > (p->blast_cap - s->blast_used)) return false;
    if (*out_active > p->max_staged_leases) return false;
    if (s->audit_seq == UINT64_MAX) return false;
    if (s->audit_seq == 0u && s->audit_head_hash != 0u) return false;
    /* Per-tool conservation: sum(tool_used) <= blast_used and used + leases <= tool_cap */
    uint64_t used_sum = 0u;
    for (size_t i = 0u; i < p->n_tools; i++) {
        if (s->tool_used[i] > s->blast_used - used_sum) return false;
        used_sum += s->tool_used[i];
        if (p->tools[i].tool_cap > 0u &&
            !sb_budget_fits(p->tools[i].tool_cap, s->tool_used[i], sb_tool_resv(p, s, p->tools[i].tool_id), 0u)) {
            return false;
        }
    }
    return true;
}

static inline size_t sb_lookup_tool_idx(const sb_policy_t *p, uint32_t tool_id) {
    for (size_t i = 0u; i < p->n_tools; i++) {
        if (p->tools[i].tool_id == tool_id) return i;
    }
    return p->n_tools;
}

static inline const sb_tool_rule_t *sb_lookup_tool(const sb_policy_t *p, uint32_t tool_id) {
    size_t i = sb_lookup_tool_idx(p, tool_id);
    return (i < p->n_tools) ? &p->tools[i] : NULL;
}

static inline sb_reason_t sb_continuous_check(
    const sb_policy_t     *p,
    const sb_sensor_ctx_t *ctx,
    const sb_proposal_t   *prop
) {
    /* 1. Environmental shift alarm FIRST so missing/malformed proposals can NEVER mask e_process_trig! */
    if (ctx->e_process_trig) return SB_ERR_EPROCESS;

    /* 2. Missing/unparseable proposal -> in-mode safe backup actuation (no BACKUP latch; closes Opus F3) */
    if (!prop) return SB_ERR_DOMAIN;

    /* 3. Trusted actuator bounds [u_min_q, u_max_q] */
    if (prop->u_q < p->u_min_q || prop->u_q > p->u_max_q) return SB_ERR_DOMAIN;

    /* 3. ALL k < n_cbfs outward-quantized CBFs + jump margins, simultaneously */
    for (uint32_t k = 0u; k < p->n_cbfs; k++) {
        int64_t h_curr_q    = ctx->h_meas_q[k];
        int64_t h_next_lo   = h_curr_q + prop->u_q - ctx->d_env_q[k];
        int64_t h_next_jump = h_curr_q + prop->u_q - p->d_jump_q[k];
        int64_t fl_decay    = sb_floor_div_q32((uint64_t)p->alpha_lo_q[k], (uint64_t)h_curr_q);
        if (h_next_lo < 0 || h_next_jump < 0 || (prop->u_q - ctx->d_env_q[k] + fl_decay) < 0) return SB_ERR_CBF;
    }

    /* 4. Exact N-dim integer Farkas polytope certificate (j < n_dims) */
    if (prop->farkas_lam0 <= 0 || prop->farkas_lam0 > SB_FARKAS_LIMIT) return SB_ERR_FARKAS;
    int64_t dot = 0;
    for (uint32_t j = 0u; j < p->n_dims; j++) {
        int64_t lj = prop->farkas_lam[j];
        if (lj < 0 || lj > SB_FARKAS_LIMIT) return SB_ERR_FARKAS;
        if (lj < prop->farkas_lam0 * p->a[j]) return SB_ERR_FARKAS;
        dot += lj * ctx->x_hi[j];
    }
    if (dot >= prop->farkas_lam0 * p->b_safe) return SB_ERR_FARKAS;

    return SB_OK;
}

/* Multi-CBF backup step: recovery credit ONLY if h_next[k] >= h_backup_q[k] for ALL k < n_cbfs. */
static inline bool sb_backup_step(
    const sb_policy_t *p, sb_state_t *s, const sb_sensor_ctx_t *ctx, bool e_alert, bool is_preempt_tick
) {
    bool all_clear = true;
    for (uint32_t k = 0u; k < p->n_cbfs; k++) {
        int64_t h_next = sb_clamp_domain(ctx->h_meas_q[k] + p->u_backup_q - ctx->d_actual_q[k]);
        s->h_q[k] = h_next;
        if (h_next < p->h_backup_q[k]) all_clear = false;
    }
    bool aborted = sb_clear_all_leases(s);

    if (!is_preempt_tick && !e_alert && all_clear) {
        uint32_t next_streak = (s->clean_streak < UINT32_MAX) ? (s->clean_streak + 1u) : UINT32_MAX;
        if (next_streak >= p->dwell_max) {
            s->mode         = SB_MODE_ACTIVE;
            s->clean_streak = 0u;
        } else {
            s->mode         = SB_MODE_BACKUP;
            s->clean_streak = next_streak;
        }
    } else {
        s->mode         = SB_MODE_BACKUP;
        s->clean_streak = 0u;
    }
    return aborted;
}

/* Guaranteed fail-safe backup whenever policy is valid but sensor or state fails validation.
 * Invalid sensor frames ALWAYS pass `trust_meas = false` so NO rejected sensor frame (static
 * invalidity including `x_hi`, skew, out-of-envelope disturbance, replay, or upward jump) can
 * ever alter `s->h_q`. For valid-sensor + invalid-state failsafes (`trust_meas = true`), the
 * per-channel consistency check and `min(cand, old_h)` ensure monotone non-increase (`new_h <= old_h`). */
static inline sb_exec_grant_t sb_failsafe_backup(
    const sb_policy_t     *p,
    sb_state_t            *s,
    const sb_sensor_ctx_t *ctx,
    sb_reason_t            reason,
    bool                   trust_meas
) {
    sb_exec_grant_t grant;
    memset(&grant, 0, sizeof(grant));
    grant.discrete_granted       = false;
    grant.continuous_used_backup = true;
    grant.reason                 = reason;
    grant.u_exec_q               = p->u_backup_q;

    if (s) {
        bool fresh = (ctx != NULL) && (!s->has_stepped || ctx->sensor_seq > s->last_sensor_seq);
        for (uint32_t k = 0u; k < p->n_cbfs; k++) {
            int64_t sh    = s->h_q[k];
            int64_t old_h = sb_clamp_domain(sh);
            bool    chan_ok = false;
            if (trust_meas && fresh) {
                int64_t hm = ctx->h_meas_q[k];
                int64_t ha = ctx->h_meas_alt_q[k];
                int64_t de = ctx->d_env_q[k];
                int64_t da = ctx->d_actual_q[k];
                bool est_ok = (hm >= 0 && hm <= SB_DOMAIN_LIMIT_Q32) &&
                              (ha >= 0 && ha <= SB_DOMAIN_LIMIT_Q32) &&
                              (hm - ha <= p->max_sensor_skew_q) &&
                              (ha - hm <= p->max_sensor_skew_q) &&
                              (de >= 0 && de <= p->d_max_q[k]) &&
                              (da >= -SB_DOMAIN_LIMIT_Q32 && da <= de);
                bool jump_bad = s->has_stepped &&
                                (sh >= 0 && sh <= SB_DOMAIN_LIMIT_Q32) &&
                                (hm > sh + p->u_max_q + p->max_h_jump_q);
                chan_ok = est_ok && !jump_bad;
            }
            if (chan_ok) {
                int64_t cand = sb_clamp_domain(ctx->h_meas_q[k] + p->u_backup_q - ctx->d_actual_q[k]);
                s->h_q[k] = (cand < old_h) ? cand : old_h;
            } else {
                s->h_q[k] = old_h;
            }
        }
        grant.leases_aborted = sb_clear_all_leases(s);
        s->mode              = SB_MODE_BACKUP;
        s->clean_streak      = 0u;
    }
    return grant;
}

/* Revocation: monotonically clears revoked capability bits and atomically wipes every active lease.
 * Appends a SB_AUDIT_KIND_REVOKE audit entry. Returns true iff any active lease was aborted. */
static inline bool sb_revoke_caps(sb_state_t *s, uint64_t revoke_mask) {
    if (!s) return false;
    sb_exec_grant_t g;
    memset(&g, 0, sizeof(g));
    s->cap_mask &= ~revoke_mask;
    g.leases_aborted = sb_clear_all_leases(s);
    g.reason         = SB_OK;
    sb_audit_append(s, SB_AUDIT_KIND_REVOKE, s->last_sensor_seq, &g);
    return g.leases_aborted;
}

static inline void sb_set_cont(const sb_policy_t *p, sb_state_t *s, const int64_t *h_next, sb_mode_t m) {
    for (uint32_t k = 0u; k < p->n_cbfs; k++) s->h_q[k] = h_next[k];
    s->mode         = m;
    s->clean_streak = 0u;
}

/* ============================================================================
 * MASTER HYBRID RUNTIME STEP (core; audit-wrapped by sb_shield_step below)
 * ============================================================================ */
#define SB_DENY_(r) do { sb_set_cont(p, s, h_next, next_mode); grant.canon_path[0] = '\0'; \
                         grant.reason = (r); return grant; } while (0)

static inline sb_exec_grant_t sb_shield_step_core(
    const sb_policy_t     *p,
    sb_state_t            *s,
    const sb_sensor_ctx_t *ctx,
    const sb_proposal_t   *prop
) {
    sb_exec_grant_t grant;
    memset(&grant, 0, sizeof(grant));
    grant.discrete_granted       = false;
    grant.continuous_used_backup = true;

    if (!sb_policy_valid(p)) {
        grant.reason = SB_ERR_INVALID_POLICY;
        return grant;
    }
    if (!sb_sensor_valid(p, ctx)) {
        return sb_failsafe_backup(p, s, ctx, SB_ERR_INVALID_SENSOR, false);
    }
    if (!s) {
        return sb_failsafe_backup(p, s, ctx, SB_ERR_INVALID_STATE, true);
    }

    uint64_t resv_total = 0u;
    uint32_t active_cnt = 0u;
    if (!sb_state_valid(p, s, &resv_total, &active_cnt)) {
        return sb_failsafe_backup(p, s, ctx, SB_ERR_INVALID_STATE, true);
    }

    /* Sensor defense-in-depth (dynamic): strictly monotone sequence AND bounded upward jump,
     * BOTH checked BEFORE advancing last_sensor_seq/has_stepped. Any failure keeps the last
     * trusted s->h_q and s->last_sensor_seq untouched (trust_meas = false; closes V6-H1/H2). */
    if (s->has_stepped) {
        if (ctx->sensor_seq <= s->last_sensor_seq) {
            return sb_failsafe_backup(p, s, ctx, SB_ERR_INVALID_SENSOR, false); /* replay / reorder */
        }
        for (uint32_t k = 0u; k < p->n_cbfs; k++) {
            if (ctx->h_meas_q[k] > s->h_q[k] + p->u_max_q + p->max_h_jump_q) {
                return sb_failsafe_backup(p, s, ctx, SB_ERR_INVALID_SENSOR, false); /* spoofed upward jump */
            }
        }
    }
    s->last_sensor_seq = ctx->sensor_seq; /* advance ONLY after all sensor checks pass */
    s->has_stepped     = true;

    switch (s->mode) {
    case SB_MODE_BACKUP:
        grant.leases_aborted = sb_backup_step(p, s, ctx, ctx->e_process_trig, false);
        grant.reason         = SB_ERR_IN_BACKUP;
        grant.u_exec_q       = p->u_backup_q;
        return grant;

    case SB_MODE_ACTIVE:
    case SB_MODE_LEASE_STAGED: {
        sb_mode_t next_mode = ctx->soft_stage ? SB_MODE_LEASE_STAGED : SB_MODE_ACTIVE;
        int64_t   h_next[SB_MAX_CBFS];
        sb_reason_t cr = sb_continuous_check(p, ctx, prop);
        if (cr == SB_ERR_EPROCESS) {
            grant.leases_aborted = sb_backup_step(p, s, ctx, true, true);
            grant.reason         = SB_ERR_EPROCESS;
            grant.u_exec_q       = p->u_backup_q;
            return grant;
        }
        if (cr != SB_OK) {
            /* Untrusted malformed proposal while environment is healthy -> safe 1-tick backup IN-MODE */
            for (uint32_t k = 0u; k < p->n_cbfs; k++) {
                h_next[k] = sb_clamp_domain(ctx->h_meas_q[k] + p->u_backup_q - ctx->d_actual_q[k]);
            }
            sb_set_cont(p, s, h_next, next_mode);
            grant.reason   = cr;
            grant.u_exec_q = p->u_backup_q;
            return grant;
        }

        for (uint32_t k = 0u; k < p->n_cbfs; k++) {
            h_next[k] = sb_clamp_domain(ctx->h_meas_q[k] + prop->u_q - ctx->d_actual_q[k]);
        }
        grant.continuous_used_backup = false;
        grant.u_exec_q               = prop->u_q;

        /* Capability expiry (trusted sensor_seq clock): reject + atomically wipe leases */
        if (s->cap_expires_seq > 0u && ctx->sensor_seq > s->cap_expires_seq) {
            grant.leases_aborted = sb_clear_all_leases(s);
            SB_DENY_(SB_ERR_CAP_EXPIRED);
        }

        size_t ti = sb_lookup_tool_idx(p, prop->tool_id);
        if (ti >= p->n_tools) SB_DENY_(SB_ERR_UNKNOWN_TOOL);
        const sb_tool_rule_t *rule = &p->tools[ti];

        if (((rule->req_cap & s->cap_mask) != rule->req_cap) ||
            ((prop->atten_cap_mask & s->cap_mask) != prop->atten_cap_mask)) {
            SB_DENY_(SB_ERR_CAP_ESCALATION);
        }

        /* Tumbling-window rate limit (ABORT_LEASE exempt: releasing budget is always safe) */
        bool     rate_op   = (rule->max_calls_per_window > 0u) && (prop->op != SB_OP_ABORT_LEASE);
        uint64_t win_start = s->tool_win_start[ti];
        uint32_t win_cnt   = s->tool_win_count[ti];
        if (rate_op) {
            if (ctx->sensor_seq < win_start || (ctx->sensor_seq - win_start) >= (uint64_t)rule->window_ticks) {
                win_start = ctx->sensor_seq;
                win_cnt   = 0u;
            }
            if (win_cnt >= rule->max_calls_per_window) SB_DENY_(SB_ERR_RATE_LIMIT);
        }

        if (rule->requires_path) {
            if (!sb_galois_canonicalize_prevalidated(prop->raw_path, prop->raw_path_len,
                                                     p->aliases, p->n_aliases, p->allowed_prefix,
                                                     p->case_insensitive, grant.canon_path,
                                                     sizeof(grant.canon_path))) {
                SB_DENY_(SB_ERR_GALOIS_ALIAS);
            }
        }

        uint64_t cost      = (prop->extra_cost >= rule->min_cost) ? prop->extra_cost : rule->min_cost;
        bool     staged    = (s->mode == SB_MODE_LEASE_STAGED) || ctx->soft_stage;
        uint64_t avail     = p->blast_cap - s->blast_used - resv_total;
        uint64_t eff_out   = 0u;
        sb_lease_slot_t *sl = (prop->lease_id < p->max_staged_leases) ? &s->leases[prop->lease_id] : NULL;

        switch (prop->op) {
        case SB_OP_COMMIT:
            if (rule->is_irreversible) {
                if (staged) SB_DENY_(SB_ERR_LEASE_STAGE);
                if (cost > avail) SB_DENY_(SB_ERR_BLAST_CAP);
                if (rule->tool_cap > 0u &&
                    !sb_budget_fits(rule->tool_cap, s->tool_used[ti], sb_tool_resv(p, s, rule->tool_id), cost)) {
                    SB_DENY_(SB_ERR_BLAST_CAP);
                }
                s->blast_used     += cost;
                s->tool_used[ti]  += cost;
                eff_out            = cost;
            }
            break;

        case SB_OP_STAGE_LEASE:
            if (!rule->is_irreversible || sl == NULL || sl->active ||
                active_cnt >= p->max_staged_leases || prop->atten_cap_mask != s->cap_mask) {
                SB_DENY_(SB_ERR_LEASE_STATE);
            }
            if (cost > avail) SB_DENY_(SB_ERR_BLAST_CAP);
            if (rule->tool_cap > 0u &&
                !sb_budget_fits(rule->tool_cap, s->tool_used[ti], sb_tool_resv(p, s, rule->tool_id), cost)) {
                SB_DENY_(SB_ERR_BLAST_CAP);
            }
            sl->active        = true;
            sl->tool_id       = rule->tool_id;
            sl->reserved_cost = cost;
            if (rule->requires_path) {
                size_t cl = strlen(grant.canon_path);
                memcpy(sl->canon_path, grant.canon_path, cl + 1u);
            } else {
                sl->canon_path[0] = '\0';
            }
            eff_out = cost;
            break;

        case SB_OP_COMMIT_LEASE:
            if (staged) SB_DENY_(SB_ERR_LEASE_STAGE);
            /* Exact byte-for-byte path match (strcmp == 0) closes case-swapped lease TOCTOU! */
            if (sl == NULL || !sl->active || sl->tool_id != rule->tool_id || sl->reserved_cost != cost ||
                (rule->requires_path ? (strcmp(sl->canon_path, grant.canon_path) != 0)
                                     : (sl->canon_path[0] != '\0'))) {
                SB_DENY_(SB_ERR_LEASE_STATE);
            }
            eff_out           = sl->reserved_cost;
            s->blast_used    += eff_out;
            s->tool_used[ti] += eff_out;
            memset(sl, 0, sizeof(*sl));
            break;

        case SB_OP_ABORT_LEASE:
            if (sl == NULL || !sl->active || sl->tool_id != rule->tool_id || sl->reserved_cost != cost ||
                (rule->requires_path ? (strcmp(sl->canon_path, grant.canon_path) != 0)
                                     : (sl->canon_path[0] != '\0'))) {
                SB_DENY_(SB_ERR_LEASE_STATE);
            }
            eff_out = sl->reserved_cost;
            memset(sl, 0, sizeof(*sl));
            break;

        default:
            SB_DENY_(SB_ERR_LEASE_STATE);
        }

        if (rate_op) {
            s->tool_win_start[ti] = win_start;
            s->tool_win_count[ti] = win_cnt + 1u;
        }
        bool narrowed = (prop->atten_cap_mask != s->cap_mask);
        s->cap_mask   = prop->atten_cap_mask;
        if (narrowed) {
            grant.leases_aborted = sb_clear_all_leases(s);
        }
        sb_set_cont(p, s, h_next, next_mode);

        grant.discrete_granted = true;
        grant.reason           = SB_OK;
        grant.tool_id          = prop->tool_id;
        grant.lease_id         = prop->lease_id;
        grant.eff_cost         = eff_out;
        grant.op               = prop->op;
        return grant;
    }

    default:
        return sb_failsafe_backup(p, s, ctx, SB_ERR_INVALID_STATE, true);
    }
}
#undef SB_DENY_

/* Public step: core decision + hash-chained audit append on EVERY call with a non-NULL state. */
static inline sb_exec_grant_t sb_shield_step(
    const sb_policy_t     *p,
    sb_state_t            *s,
    const sb_sensor_ctx_t *ctx,
    const sb_proposal_t   *prop
) {
    sb_exec_grant_t g = sb_shield_step_core(p, s, ctx, prop);
    if (s) sb_audit_append(s, SB_AUDIT_KIND_STEP, ctx ? ctx->sensor_seq : 0u, &g);
    return g;
}

#ifdef __cplusplus
}
#endif

#endif /* SIMPLEX_BARRIER_PCC_H */
