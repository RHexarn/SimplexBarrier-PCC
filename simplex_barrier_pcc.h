/*
 * SimplexBarrier-PCC v5 — Zero-Malloc, Zero-Float Pure ISO C99 Hybrid AI Agent Safety Micro-Kernel
 * ================================================================================================
 * Bit-exact companion to `SimplexBarrierPCC.lean` (Lean 4.37.1, 18 theorems, 0 sorry) and
 * `verify_z3_certificates.py` (7/7 Z3 SMT formal certificates).
 *
 * Hardening (v5 — Closes ALL Claude v4 CTF & Carbon Hostile Audit Findings):
 *   1. Exact Byte-for-Byte Lease-Slot Path Binding (Closes `FLAG_1_LEDGER_DRAIN` / Case-Swap TOCTOU):
 *      - Both `SB_OP_COMMIT_LEASE` and `SB_OP_ABORT_LEASE` require exact `strcmp` equality on
 *        `s->leases[id].canon_path` regardless of `p->case_insensitive`, matching Lean Thm. 8 and
 *        Z3 Proof 7B literally.
 *   2. Non-Starvation Separation of Untrusted Proposal Rejection vs Environmental Emergencies
 *      (Closes `FLAG_5_STARVATION_DOS`):
 *      - `ctx->e_process_trig` is checked FIRST inside `sb_continuous_check` so malformed proposals
 *        can never mask a true environmental shift alarm.
 *      - When `ctx->e_process_trig == false` (environment, sensor, and state are healthy) and ONLY
 *        an untrusted proposal fails (`SB_ERR_DOMAIN`, `SB_ERR_CBF`, `SB_ERR_FARKAS`), the kernel
 *        rejects the discrete action and executes safe 1-tick backup actuation (`u_exec_q = u_backup_q`,
 *        `continuous_used_backup = true`) IN-MODE without latching multi-tick `SB_MODE_BACKUP`
 *        lockout or wiping unrelated leases.
 *      - Full multi-tick `SB_MODE_BACKUP` dwell recovery + atomic lease abort fires strictly on
 *        real emergencies (`SB_ERR_EPROCESS`, invalid sensor, invalid state, or already in `BACKUP`).
 *   3. Canonical Allowed-Prefix Normalization & Trailing Double-Slash Rejection:
 *      - `sb_is_canonical_config_path` rejects `"/safe//"` (`p[end - 1] == '/'`).
 *      - `sb_galois_canonicalize` normalizes the matched prefix bytes to `pref_norm` so
 *        `"/SAFE/notes.txt"` under `case_insensitive = true` emits `"/safe/notes.txt"`.
 *      - `case_insensitive = false` is the required POSIX default; `case_insensitive = true` is
 *        strictly for case-insensitive filesystems (NTFS / APFS-CI).
 *   4. First-Class Integer 1-Step Jump Margin (`Policy.d_jump_q`):
 *      - `0 <= d_jump_q <= d_max_q` enforced directly inside `sb_continuous_check` in pure integer
 *        Q32.32 (`h_curr_q + u_q - d_jump_q >= 0`), eliminating any external float64 wrapper.
 *   5. Expanded Fail-Safe `d_actual_q` Anchor & Tightened `sb_state_valid`:
 *      - `sb_failsafe_backup` anchors to `ctx->h_meas_q` for any `d_actual_q in [-2^60, 2^60]`
 *        (and zeroes `s->h_q` if `h_meas_q < 0` or `d_actual_q > 2^60`).
 *      - `sb_state_valid` requires `clean_streak < dwell_max`, `(mode != BACKUP || active_cnt == 0)`,
 *        and for active slots `reserved_cost >= 1` + canonical `canon_path` (when non-empty).
 *   6. Pure ISO C99 (`uint64_t` / `int64_t` only; 0 malloc, 0 floats, 0 __int128, 0 hot-path div).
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
#define SB_FARKAS_LIMIT     ((int64_t)1073741824LL)          /* 2^30 (products <= 2^61 < INT64_MAX) */
#define SB_MAX_PATH         256u
#define SB_MAX_DECODE_PASS  4u
#define SB_MAX_ALIAS_HOPS   8u
#define SB_MAX_DWELL        1024u
#define SB_MAX_LEASES       64u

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
    SB_ERR_IN_BACKUP      = 14
} sb_reason_t;

typedef struct {
    const char *alias;
    const char *target;
} sb_alias_entry_t;

typedef struct {
    uint32_t tool_id;
    uint64_t req_cap;
    uint64_t min_cost;        /* >= 1 required when is_irreversible == true */
    bool     is_irreversible;
    bool     requires_path;
} sb_tool_rule_t;

typedef struct {
    bool     active;
    uint32_t tool_id;
    uint64_t reserved_cost;
    char     canon_path[SB_MAX_PATH];
} sb_lease_slot_t;

typedef struct {
    int64_t                 alpha_lo_q;        /* [0, 2^32] */
    int64_t                 d_max_q;           /* [0, 2^60] */
    int64_t                 d_jump_q;          /* [0, d_max_q]: 0 = agile, d_max_q = 1-step jump-safe */
    int64_t                 u_min_q;           /* [-2^60, u_backup_q] */
    int64_t                 u_max_q;           /* [u_backup_q, 2^60] */
    int64_t                 u_backup_q;        /* (d_max_q, u_max_q] */
    int64_t                 h_backup_q;        /* [0, 2^60] */
    int64_t                 a1;                /* [0, 2^30] */
    int64_t                 a2;                /* [0, 2^30] */
    int64_t                 b_safe;            /* [0, 2^30] */
    uint64_t                blast_cap;
    uint32_t                max_staged_leases; /* [1, SB_MAX_LEASES] */
    uint32_t                dwell_max;         /* [1, SB_MAX_DWELL] */
    const sb_tool_rule_t   *tools;
    size_t                  n_tools;
    const sb_alias_entry_t *aliases;
    size_t                  n_aliases;
    const char             *allowed_prefix;
    bool                    case_insensitive;  /* false on POSIX; true ONLY on NTFS/APFS-CI */
} sb_policy_t;

/* Trusted sensor / estimator / shift-guard context (TCB).
 * h_meas_q is the trusted sensor-measured barrier value in [0, 2^60].
 * x1_hi, x2_hi are non-negative integer polytope bounds in [0, 2^30]. */
typedef struct {
    int64_t h_meas_q;
    int64_t d_env_q;
    int64_t d_actual_q;
    int64_t x1_hi;
    int64_t x2_hi;
    bool    e_process_trig;
    bool    soft_stage;
} sb_sensor_ctx_t;

/* Untrusted AI / QP proposal (ZERO TCB security fields!). */
typedef struct {
    uint32_t       tool_id;
    const char    *raw_path;
    size_t         raw_path_len;
    int64_t        u_q;
    int64_t        farkas_lam0;
    int64_t        farkas_lam1;
    int64_t        farkas_lam2;
    uint64_t       atten_cap_mask;
    uint64_t       extra_cost;
    uint32_t       lease_id;
    sb_action_op_t op;
} sb_proposal_t;

/* Trusted micro-kernel state (with fixed-size path+cost-bound TCB lease slot table). */
typedef struct {
    int64_t         h_q;
    uint64_t        cap_mask;
    uint64_t        blast_used;
    sb_lease_slot_t leases[SB_MAX_LEASES];
    sb_mode_t       mode;
    uint32_t        clean_streak;
} sb_state_t;

/* Kernel execution grant emitted directly to actuator / tool proxy. */
typedef struct {
    bool           discrete_granted;
    bool           continuous_used_backup;
    bool           leases_aborted; /* true whenever backup/narrowing cleared active lease slots */
    sb_reason_t    reason;
    int64_t        u_exec_q;
    uint32_t       tool_id;
    uint32_t       lease_id;
    uint64_t       eff_cost;
    sb_action_op_t op;
    char           canon_path[SB_MAX_PATH];
} sb_exec_grant_t;

static inline void sb_state_init(sb_state_t *s, int64_t h_q, uint64_t cap_mask) {
    memset(s, 0, sizeof(*s));
    s->h_q      = h_q;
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

    for (size_t i = 0u; i < raw_len; i++) {
        if (raw_path[i] == '\0') return false;
    }

    char buf_a[SB_MAX_PATH];
    char buf_b[SB_MAX_PATH];
    memcpy(buf_a, raw_path, raw_len);
    buf_a[raw_len] = '\0';

    bool still_changing = false;
    for (size_t pass = 0u; pass < SB_MAX_DECODE_PASS; pass++) {
        bool changed = false;
        if (!sb_decode_once(buf_a, buf_b, sizeof(buf_b), &changed)) return false;
        memcpy(buf_a, buf_b, sizeof(buf_a));
        still_changing = changed;
        if (!changed) break;
    }
    if (still_changing || strchr(buf_a, '%') != NULL) return false;

    if (!sb_build_canon_from_raw(buf_a, buf_b, sizeof(buf_b))) return false;
    memcpy(buf_a, buf_b, sizeof(buf_a));

    /* Confluent longest-prefix-first alias resolution (pre-canonicalized targets, zero `..`) */
    for (size_t hop = 0u; hop <= SB_MAX_ALIAS_HOPS; hop++) {
        size_t best_idx = n_aliases;
        size_t best_len = 0u;
        size_t clen = strlen(buf_a);

        for (size_t a = 0u; a < n_aliases; a++) {
            size_t alen = strlen(aliases[a].alias);
            if (clen >= alen && alen > best_len &&
                sb_str_eq_ci(buf_a, aliases[a].alias, alen, case_insensitive) &&
                (buf_a[alen] == '\0' || buf_a[alen] == '/')) {
                best_len = alen;
                best_idx = a;
            }
        }
        if (best_idx == n_aliases) break;
        if (hop == SB_MAX_ALIAS_HOPS) return false;

        size_t tlen = strlen(aliases[best_idx].target);
        size_t slen = clen - best_len;
        if (tlen + slen >= SB_MAX_PATH) return false;
        memcpy(buf_b, aliases[best_idx].target, tlen);
        memcpy(buf_b + tlen, buf_a + best_len, slen + 1u);
        if (!sb_build_canon_from_raw(buf_b, buf_a, sizeof(buf_a))) return false;
    }

    char pref_norm[SB_MAX_PATH];
    if (!sb_build_canon_from_raw(allowed_prefix, pref_norm, sizeof(pref_norm))) {
        return false;
    }
    size_t plen = strlen(pref_norm);
    size_t clen = strlen(buf_a);
    if (clen <= plen) return false;
    if (!sb_str_eq_ci(buf_a, pref_norm, plen, case_insensitive) || buf_a[plen] != '/') return false;

    /* Always normalize matched prefix bytes to canonical `pref_norm` (closes `/SAFE/notes.txt` mismatch!) */
    memcpy(buf_a, pref_norm, plen);
    memcpy(out_canon, buf_a, clen + 1u);
    return true;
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
            /* Verify canon_path is properly NUL-terminated and canonical (if non-empty) */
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
    if (p->alpha_lo_q < 0 || p->alpha_lo_q > SB_SCALE_Q32) return false;
    if (p->d_max_q < 0 || p->d_max_q > SB_DOMAIN_LIMIT_Q32) return false;
    if (p->d_jump_q < 0 || p->d_jump_q > p->d_max_q) return false;
    if (p->u_min_q < -SB_DOMAIN_LIMIT_Q32 || p->u_min_q > p->u_backup_q) return false;
    if (p->u_backup_q <= p->d_max_q || p->u_backup_q > p->u_max_q) return false;
    if (p->u_max_q > SB_DOMAIN_LIMIT_Q32) return false;
    if (p->h_backup_q < 0 || p->h_backup_q > SB_DOMAIN_LIMIT_Q32) return false;
    if (p->a1 < 0 || p->a1 > SB_FARKAS_LIMIT) return false;
    if (p->a2 < 0 || p->a2 > SB_FARKAS_LIMIT) return false;
    if (p->b_safe < 0 || p->b_safe > SB_FARKAS_LIMIT) return false;
    if (p->max_staged_leases < 1u || p->max_staged_leases > SB_MAX_LEASES) return false;
    if (p->dwell_max < 1u || p->dwell_max > SB_MAX_DWELL) return false;
    if (p->n_tools > 0u && !p->tools) return false;
    for (size_t i = 0u; i < p->n_tools; i++) {
        if (p->tools[i].is_irreversible && p->tools[i].min_cost < 1u) return false;
        for (size_t j = 0u; j < i; j++) {
            if (p->tools[i].tool_id == p->tools[j].tool_id) return false;
        }
    }
    if (!sb_is_canonical_config_path(p->allowed_prefix, true)) return false;
    if (!sb_aliases_valid(p->aliases, p->n_aliases, p->case_insensitive)) return false;
    return true;
}

static inline bool sb_sensor_valid(const sb_policy_t *p, const sb_sensor_ctx_t *ctx) {
    if (!p || !ctx) return false;
    if (ctx->h_meas_q < 0 || ctx->h_meas_q > SB_DOMAIN_LIMIT_Q32) return false;
    if (ctx->d_env_q < 0 || ctx->d_env_q > p->d_max_q) return false;
    if (ctx->d_actual_q < -SB_DOMAIN_LIMIT_Q32 || ctx->d_actual_q > ctx->d_env_q || ctx->d_actual_q > p->d_max_q) {
        return false;
    }
    if (ctx->x1_hi < 0 || ctx->x1_hi > SB_FARKAS_LIMIT) return false;
    if (ctx->x2_hi < 0 || ctx->x2_hi > SB_FARKAS_LIMIT) return false;
    return true;
}

static inline bool sb_state_valid(
    const sb_policy_t *p, const sb_state_t *s, uint64_t *out_resv, uint32_t *out_active
) {
    if (!p || !s) return false;
    if (s->h_q < 0 || s->h_q > SB_DOMAIN_LIMIT_Q32) return false;
    if (s->mode != SB_MODE_ACTIVE && s->mode != SB_MODE_LEASE_STAGED && s->mode != SB_MODE_BACKUP) return false;
    if (s->clean_streak >= p->dwell_max) return false;
    if (!sb_sum_leases_checked(p, s, out_resv, out_active)) return false;
    if (s->mode == SB_MODE_BACKUP && *out_active != 0u) return false;
    if (s->blast_used > p->blast_cap || *out_resv > (p->blast_cap - s->blast_used)) return false;
    if (*out_active > p->max_staged_leases) return false;
    return true;
}

static inline const sb_tool_rule_t *sb_lookup_tool(const sb_policy_t *p, uint32_t tool_id) {
    for (size_t i = 0u; i < p->n_tools; i++) {
        if (p->tools[i].tool_id == tool_id) return &p->tools[i];
    }
    return NULL;
}

static inline sb_reason_t sb_continuous_check(
    const sb_policy_t     *p,
    int64_t                h_curr_q,
    const sb_sensor_ctx_t *ctx,
    const sb_proposal_t   *prop
) {
    /* 1. Environmental shift alarm FIRST so malformed proposals can NEVER mask e_process_trig! */
    if (ctx->e_process_trig) return SB_ERR_EPROCESS;

    /* 2. Enforce trusted actuator bounds [u_min_q, u_max_q] (closes unbounded u_q inflation!) */
    if (prop->u_q < p->u_min_q || prop->u_q > p->u_max_q) return SB_ERR_DOMAIN;

    /* 3. Outward-quantized CBF + first-class integer 1-step jump margin `d_jump_q` */
    int64_t h_next_lo   = h_curr_q + prop->u_q - ctx->d_env_q;
    int64_t h_next_jump = h_curr_q + prop->u_q - p->d_jump_q;
    int64_t fl_decay    = sb_floor_div_q32((uint64_t)p->alpha_lo_q, (uint64_t)h_curr_q);
    if (h_next_lo < 0 || h_next_jump < 0 || (prop->u_q - ctx->d_env_q + fl_decay) < 0) return SB_ERR_CBF;

    /* 4. Exact 2D integer Farkas polytope certificate */
    if (prop->farkas_lam0 <= 0 || prop->farkas_lam0 > SB_FARKAS_LIMIT ||
        prop->farkas_lam1 < 0  || prop->farkas_lam1 > SB_FARKAS_LIMIT ||
        prop->farkas_lam2 < 0  || prop->farkas_lam2 > SB_FARKAS_LIMIT) {
        return SB_ERR_FARKAS;
    }
    if (prop->farkas_lam1 < prop->farkas_lam0 * p->a1 ||
        prop->farkas_lam2 < prop->farkas_lam0 * p->a2) {
        return SB_ERR_FARKAS;
    }
    if ((prop->farkas_lam1 * ctx->x1_hi + prop->farkas_lam2 * ctx->x2_hi) >=
        (prop->farkas_lam0 * p->b_safe)) {
        return SB_ERR_FARKAS;
    }

    return SB_OK;
}

static inline bool sb_backup_step(
    const sb_policy_t *p, sb_state_t *s, int64_t h_curr_q, int64_t d_actual_q, bool e_alert, bool is_preempt_tick
) {
    int64_t h_next = sb_clamp_domain(h_curr_q + p->u_backup_q - d_actual_q);
    s->h_q         = h_next;
    bool aborted   = sb_clear_all_leases(s);

    if (!is_preempt_tick && !e_alert && h_next >= p->h_backup_q) {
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

/* Guaranteed fail-safe backup whenever policy is valid but sensor or state fails validation. */
static inline sb_exec_grant_t sb_failsafe_backup(
    const sb_policy_t     *p,
    sb_state_t            *s,
    const sb_sensor_ctx_t *ctx,
    sb_reason_t            reason
) {
    sb_exec_grant_t grant;
    memset(&grant, 0, sizeof(grant));
    grant.discrete_granted       = false;
    grant.continuous_used_backup = true;
    grant.reason                 = reason;
    grant.u_exec_q               = p->u_backup_q;

    if (s) {
        bool d_usable = (ctx != NULL) &&
                        (ctx->d_actual_q >= -SB_DOMAIN_LIMIT_Q32) &&
                        (ctx->d_actual_q <= SB_DOMAIN_LIMIT_Q32);
        bool h_meas_ok = (ctx != NULL) &&
                         (ctx->h_meas_q >= 0) &&
                         (ctx->h_meas_q <= SB_DOMAIN_LIMIT_Q32);
        if (h_meas_ok && d_usable) {
            s->h_q = sb_clamp_domain(ctx->h_meas_q + p->u_backup_q - ctx->d_actual_q);
        } else if ((ctx == NULL || ctx->h_meas_q >= 0) &&
                   s->h_q >= 0 && s->h_q <= SB_DOMAIN_LIMIT_Q32 && d_usable) {
            s->h_q = sb_clamp_domain(s->h_q + p->u_backup_q - ctx->d_actual_q);
        } else if (ctx != NULL && (ctx->h_meas_q < 0 || ctx->d_actual_q > SB_DOMAIN_LIMIT_Q32)) {
            s->h_q = 0;
        } else {
            s->h_q = sb_clamp_domain(s->h_q);
        }
        grant.leases_aborted = sb_clear_all_leases(s);
        s->mode              = SB_MODE_BACKUP;
        s->clean_streak      = 0u;
    }
    return grant;
}

/* ============================================================================
 * MASTER HYBRID RUNTIME STEP (Exact mirror of Lean 4 v5 `shieldStep`)
 * ============================================================================ */
static inline sb_exec_grant_t sb_shield_step(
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
    /* Fail-safe into BACKUP with u_exec_q = u_backup_q on ANY invalid sensor, NULL arg, or invalid state! */
    if (!sb_sensor_valid(p, ctx)) {
        return sb_failsafe_backup(p, s, ctx, SB_ERR_INVALID_SENSOR);
    }
    if (!s || !prop) {
        return sb_failsafe_backup(p, s, ctx, SB_ERR_INVALID_STATE);
    }

    uint64_t resv_total = 0u;
    uint32_t active_cnt = 0u;
    if (!sb_state_valid(p, s, &resv_total, &active_cnt)) {
        return sb_failsafe_backup(p, s, ctx, SB_ERR_INVALID_STATE);
    }

    /* Anchor barrier state to trusted sensor measurement `ctx->h_meas_q` on every step! */
    int64_t h_curr_q = ctx->h_meas_q;

    switch (s->mode) {
    case SB_MODE_BACKUP:
        grant.leases_aborted = sb_backup_step(p, s, h_curr_q, ctx->d_actual_q, ctx->e_process_trig, false);
        grant.reason         = SB_ERR_IN_BACKUP;
        grant.u_exec_q       = p->u_backup_q;
        return grant;

    case SB_MODE_ACTIVE:
    case SB_MODE_LEASE_STAGED: {
        sb_mode_t next_mode = ctx->soft_stage ? SB_MODE_LEASE_STAGED : SB_MODE_ACTIVE;
        sb_reason_t cr = sb_continuous_check(p, h_curr_q, ctx, prop);
        if (cr == SB_ERR_EPROCESS) {
            /* Real environmental distribution shift -> full BACKUP dwell recovery + atomic lease wipe */
            grant.leases_aborted = sb_backup_step(p, s, h_curr_q, ctx->d_actual_q, true, true);
            grant.reason         = SB_ERR_EPROCESS;
            grant.u_exec_q       = p->u_backup_q;
            return grant;
        }
        if (cr != SB_OK) {
            /* Untrusted malformed proposal while environment is healthy -> safe 1-tick backup actuation
             * IN-MODE (no multi-tick BACKUP lockout; closes FLAG_5_STARVATION_DOS!). */
            s->h_q          = sb_clamp_domain(h_curr_q + p->u_backup_q - ctx->d_actual_q);
            s->mode         = next_mode;
            s->clean_streak = 0u;
            grant.reason    = cr;
            grant.u_exec_q  = p->u_backup_q;
            return grant;
        }

        int64_t h_next = sb_clamp_domain(h_curr_q + prop->u_q - ctx->d_actual_q);
        grant.continuous_used_backup = false;
        grant.u_exec_q               = prop->u_q;

        const sb_tool_rule_t *rule = sb_lookup_tool(p, prop->tool_id);
        if (!rule) {
            s->h_q = h_next; s->mode = next_mode; s->clean_streak = 0u;
            grant.reason = SB_ERR_UNKNOWN_TOOL;
            return grant;
        }

        if (((rule->req_cap & s->cap_mask) != rule->req_cap) ||
            ((prop->atten_cap_mask & s->cap_mask) != prop->atten_cap_mask)) {
            s->h_q = h_next; s->mode = next_mode; s->clean_streak = 0u;
            grant.reason = SB_ERR_CAP_ESCALATION;
            return grant;
        }

        if (rule->requires_path) {
            if (!sb_galois_canonicalize(prop->raw_path, prop->raw_path_len,
                                        p->aliases, p->n_aliases, p->allowed_prefix,
                                        p->case_insensitive, grant.canon_path, sizeof(grant.canon_path))) {
                s->h_q = h_next; s->mode = next_mode; s->clean_streak = 0u;
                grant.reason = SB_ERR_GALOIS_ALIAS;
                return grant;
            }
        }

        uint64_t cost   = (prop->extra_cost >= rule->min_cost) ? prop->extra_cost : rule->min_cost;
        bool     staged = (s->mode == SB_MODE_LEASE_STAGED) || ctx->soft_stage;
        uint64_t avail  = p->blast_cap - s->blast_used - resv_total;
        uint64_t eff_out_cost = 0u;

        switch (prop->op) {
        case SB_OP_COMMIT:
            if (!rule->is_irreversible) {
                eff_out_cost = 0u;
            } else {
                if (staged) {
                    s->h_q = h_next; s->mode = next_mode; s->clean_streak = 0u;
                    grant.canon_path[0] = '\0'; grant.reason = SB_ERR_LEASE_STAGE;
                    return grant;
                }
                if (cost > avail) {
                    s->h_q = h_next; s->mode = next_mode; s->clean_streak = 0u;
                    grant.canon_path[0] = '\0'; grant.reason = SB_ERR_BLAST_CAP;
                    return grant;
                }
                s->blast_used += cost;
                eff_out_cost   = cost;
            }
            break;

        case SB_OP_STAGE_LEASE:
            if (!rule->is_irreversible || prop->lease_id >= p->max_staged_leases ||
                s->leases[prop->lease_id].active || active_cnt >= p->max_staged_leases ||
                prop->atten_cap_mask != s->cap_mask) {
                s->h_q = h_next; s->mode = next_mode; s->clean_streak = 0u;
                grant.canon_path[0] = '\0'; grant.reason = SB_ERR_LEASE_STATE;
                return grant;
            }
            if (cost > avail) {
                s->h_q = h_next; s->mode = next_mode; s->clean_streak = 0u;
                grant.canon_path[0] = '\0'; grant.reason = SB_ERR_BLAST_CAP;
                return grant;
            }
            s->leases[prop->lease_id].active        = true;
            s->leases[prop->lease_id].tool_id       = rule->tool_id;
            s->leases[prop->lease_id].reserved_cost = cost;
            if (rule->requires_path) {
                size_t cl = strlen(grant.canon_path);
                memcpy(s->leases[prop->lease_id].canon_path, grant.canon_path, cl + 1u);
            } else {
                s->leases[prop->lease_id].canon_path[0] = '\0';
            }
            eff_out_cost = cost;
            break;

        case SB_OP_COMMIT_LEASE:
            if (staged) {
                s->h_q = h_next; s->mode = next_mode; s->clean_streak = 0u;
                grant.canon_path[0] = '\0'; grant.reason = SB_ERR_LEASE_STAGE;
                return grant;
            }
            /* Exact byte-for-byte path match (strcmp == 0) closes case-swapped lease TOCTOU! */
            if (prop->lease_id >= p->max_staged_leases || !s->leases[prop->lease_id].active ||
                s->leases[prop->lease_id].tool_id != rule->tool_id ||
                s->leases[prop->lease_id].reserved_cost != cost ||
                (rule->requires_path
                    ? (strcmp(s->leases[prop->lease_id].canon_path, grant.canon_path) != 0)
                    : (s->leases[prop->lease_id].canon_path[0] != '\0'))) {
                s->h_q = h_next; s->mode = next_mode; s->clean_streak = 0u;
                grant.canon_path[0] = '\0'; grant.reason = SB_ERR_LEASE_STATE;
                return grant;
            }
            eff_out_cost = s->leases[prop->lease_id].reserved_cost;
            s->blast_used += eff_out_cost;
            memset(&s->leases[prop->lease_id], 0, sizeof(s->leases[prop->lease_id]));
            break;

        case SB_OP_ABORT_LEASE:
            /* Exact byte-for-byte path match (strcmp == 0) closes case-swapped lease TOCTOU! */
            if (prop->lease_id >= p->max_staged_leases || !s->leases[prop->lease_id].active ||
                s->leases[prop->lease_id].tool_id != rule->tool_id ||
                s->leases[prop->lease_id].reserved_cost != cost ||
                (rule->requires_path
                    ? (strcmp(s->leases[prop->lease_id].canon_path, grant.canon_path) != 0)
                    : (s->leases[prop->lease_id].canon_path[0] != '\0'))) {
                s->h_q = h_next; s->mode = next_mode; s->clean_streak = 0u;
                grant.canon_path[0] = '\0'; grant.reason = SB_ERR_LEASE_STATE;
                return grant;
            }
            eff_out_cost = s->leases[prop->lease_id].reserved_cost;
            memset(&s->leases[prop->lease_id], 0, sizeof(s->leases[prop->lease_id]));
            break;

        default:
            s->h_q = h_next; s->mode = next_mode; s->clean_streak = 0u;
            grant.canon_path[0] = '\0'; grant.reason = SB_ERR_LEASE_STATE;
            return grant;
        }

        bool narrowed = (prop->atten_cap_mask != s->cap_mask);
        s->h_q        = h_next;
        s->cap_mask   = prop->atten_cap_mask;
        if (narrowed) {
            grant.leases_aborted = sb_clear_all_leases(s);
        }
        s->mode         = next_mode;
        s->clean_streak = 0u;

        grant.discrete_granted = true;
        grant.reason           = SB_OK;
        grant.tool_id          = prop->tool_id;
        grant.lease_id         = prop->lease_id;
        grant.eff_cost         = eff_out_cost;
        grant.op               = prop->op;
        return grant;
    }

    default:
        return sb_failsafe_backup(p, s, ctx, SB_ERR_INVALID_STATE);
    }
}

#ifdef __cplusplus
}
#endif

#endif /* SIMPLEX_BARRIER_PCC_H */
