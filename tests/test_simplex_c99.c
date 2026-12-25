/*
 * SimplexBarrier-PCC v6 — Strict ISO C99 Unit Suite, Differential Oracles & Latency Benchmark
 * ==========================================================================================
 * Modes:
 *   (none)        Unit + regression suite (all v5 regressions ported + every v6 feature).
 *   --bench       Unit suite + typical vs worst-case latency / amplification-ratio benchmark.
 *   --diff        v6 step differential oracle (stdin vectors -> stdout results; see run_diff_step_oracle).
 *   --canon-diff  3-way Lean <-> C99 <-> Python canonicalizer oracle: stdin lines "<ci> <raw_path>"
 *                 (raw_path = rest of line after the first space, trailing \r\n stripped) against the
 *                 standard 5-entry alias table + prefix "/safe/"; prints "1 <canon>" or "0 -".
 *
 * v6 coverage: multi-CBF (n_cbfs = 3) composition & all-barrier recovery credit, 6-D Farkas (incl.
 * brute-force box soundness), sensor replay / reorder / dual-estimator skew / upward-jump fail-safe,
 * per-tool budgets incl. leases, tumbling-window rate limits, capability expiry & revocation,
 * hash-chained audit ring (wrap + tamper detection), and bit-exact equivalence of the v6 canonicalizer
 * fast path against the verbatim v5 reference implementation (randomized corpus).
 */
#define _POSIX_C_SOURCE 200809L

#include <assert.h>
#include <inttypes.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "simplex_barrier_pcc.h"

static int64_t q32_floor(double x) { return (int64_t)floor(x * (double)SB_SCALE_Q32); }
static int64_t q32_ceil(double x)  { return (int64_t)ceil(x * (double)SB_SCALE_Q32); }

static uint64_t g_seq = 0u;

/* Every step consumes a fresh, strictly increasing trusted sensor frame number. */
static sb_exec_grant_t STEP(const sb_policy_t *p, sb_state_t *s, sb_sensor_ctx_t *c, const sb_proposal_t *pr) {
    c->sensor_seq = ++g_seq;
    return sb_shield_step(p, s, c, pr);
}

static uint64_t g_rng = 0x9E3779B97F4A7C15ULL;
static uint64_t rng_next(void) {
    g_rng ^= g_rng << 13; g_rng ^= g_rng >> 7; g_rng ^= g_rng << 17;
    return g_rng;
}
static uint32_t rng_below(uint32_t n) { return (uint32_t)(rng_next() % (uint64_t)n); }

/* ============================================================================
 * VERBATIM v5 REFERENCE CANONICALIZER (re-parses after every alias hop) for equivalence testing
 * ============================================================================ */
static bool ref5_canonicalize(const char *raw_path, size_t raw_len, const sb_alias_entry_t *aliases,
                              size_t n_aliases, const char *allowed_prefix, bool case_insensitive,
                              char *out_canon, size_t out_cap) {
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
    if (!sb_build_canon_from_raw(allowed_prefix, pref_norm, sizeof(pref_norm))) return false;
    size_t plen = strlen(pref_norm);
    size_t clen = strlen(buf_a);
    if (clen <= plen) return false;
    if (!sb_str_eq_ci(buf_a, pref_norm, plen, case_insensitive) || buf_a[plen] != '/') return false;
    memcpy(buf_a, pref_norm, plen);
    memcpy(out_canon, buf_a, clen + 1u);
    return true;
}

/* ============================================================================
 * POLICY / CONTEXT / PROPOSAL BUILDERS
 * ============================================================================ */
static sb_policy_t base_policy(const sb_tool_rule_t *tools, size_t n_tools,
                               const sb_alias_entry_t *aliases, size_t n_aliases, bool ci) {
    sb_policy_t p;
    memset(&p, 0, sizeof(p));
    p.n_cbfs            = 1u;
    p.alpha_lo_q[0]     = q32_floor(0.25);
    p.d_max_q[0]        = q32_ceil(0.38);
    p.d_jump_q[0]       = 0;
    p.h_backup_q[0]     = q32_ceil(0.55);
    p.u_min_q           = q32_floor(-1.00);
    p.u_max_q           = q32_floor(1.00);
    p.u_backup_q        = q32_floor(0.50);
    p.n_dims            = 2u;
    p.a[0]              = 2;
    p.a[1]              = 3;
    p.b_safe            = 1000;
    p.max_sensor_skew_q = q32_ceil(0.05);
    p.max_h_jump_q      = SB_DOMAIN_LIMIT_Q32;
    p.blast_cap         = 1000u;
    p.max_staged_leases = 4u;
    p.dwell_max         = 3u;
    p.tools             = tools;
    p.n_tools           = n_tools;
    p.aliases           = aliases;
    p.n_aliases         = n_aliases;
    p.allowed_prefix    = "/safe/";
    p.case_insensitive  = ci;
    return p;
}

static sb_sensor_ctx_t mk_ctx(int64_t h, int64_t d_env, int64_t d_act) {
    sb_sensor_ctx_t c;
    memset(&c, 0, sizeof(c));
    for (uint32_t k = 0u; k < SB_MAX_CBFS; k++) {
        c.h_meas_q[k] = h; c.h_meas_alt_q[k] = h; c.d_env_q[k] = d_env; c.d_actual_q[k] = d_act;
    }
    c.x_hi[0] = 100; c.x_hi[1] = 100;
    return c;
}

static void ctx_set_h(sb_sensor_ctx_t *c, int64_t h) {
    for (uint32_t k = 0u; k < SB_MAX_CBFS; k++) { c->h_meas_q[k] = h; c->h_meas_alt_q[k] = h; }
}

static sb_proposal_t mk_prop(uint32_t tool, const char *path, int64_t u, sb_action_op_t op,
                             uint64_t extra, uint64_t atten, uint32_t lease) {
    sb_proposal_t pr;
    memset(&pr, 0, sizeof(pr));
    pr.tool_id = tool; pr.raw_path = path; pr.raw_path_len = path ? strlen(path) : 0u;
    pr.u_q = u; pr.farkas_lam0 = 1; pr.farkas_lam[0] = 2; pr.farkas_lam[1] = 3;
    pr.atten_cap_mask = atten; pr.extra_cost = extra; pr.lease_id = lease; pr.op = op;
    return pr;
}

static void set_path(sb_proposal_t *pr, const char *path) { pr->raw_path = path; pr->raw_path_len = strlen(path); }

/* ============================================================================
 * PORTED v5 REGRESSIONS (C1/FLAG_1, FLAG_5, H1, H2, M1, L1, L2, overflow, corrupt mode)
 * ============================================================================ */
static void test_v5_regressions(void) {
    const sb_tool_rule_t tools[] = {
        { .tool_id = 1u, .req_cap = 0x01ULL, .min_cost = 0u,   .is_irreversible = false, .requires_path = true  },
        { .tool_id = 2u, .req_cap = 0x02ULL, .min_cost = 50u,  .is_irreversible = true,  .requires_path = true  },
        { .tool_id = 3u, .req_cap = 0x04ULL, .min_cost = 200u, .is_irreversible = true,  .requires_path = false }
    };
    const sb_alias_entry_t aliases[] = {
        { "/safe/tmp_link", "/prod/db" },   { "/safe/ssl_link", "/etc/ssl" },
        { "/safe/hop1",     "/safe/hop2" }, { "/safe/hop2",     "/etc/passwd" },
        { "/safe/cyc_a",    "/safe/cyc_b" },{ "/safe/cyc_b",    "/safe/cyc_a" },
        { "/safe/a",        "/safe/b" },    { "/safe/a/secret", "/etc/passwd" },
        { "/safe/ok_link",  "/safe/reports/q4.json" }
    };
    const size_t n_aliases = sizeof(aliases) / sizeof(aliases[0]);
    sb_policy_t pol = base_policy(tools, 3u, aliases, n_aliases, true);
    assert(sb_policy_valid(&pol));

    sb_policy_t bad = pol;
    bad.u_max_q = q32_floor(0.40);                         assert(!sb_policy_valid(&bad));
    bad = pol; bad.u_min_q = q32_floor(0.60);              assert(!sb_policy_valid(&bad));
    bad = pol; bad.d_jump_q[0] = -1;                       assert(!sb_policy_valid(&bad));
    bad = pol; bad.d_jump_q[0] = pol.d_max_q[0] + 1;       assert(!sb_policy_valid(&bad));
    bad = pol; bad.allowed_prefix = "/safe//";             assert(!sb_policy_valid(&bad));
    bad = pol; bad.dwell_max = 0u;                         assert(!sb_policy_valid(&bad));
    const sb_alias_entry_t dotdot_alias[] = { { "/safe/l1", "/safe/l2/../ok" } };
    bad = pol; bad.aliases = dotdot_alias; bad.n_aliases = 1u; assert(!sb_policy_valid(&bad));
    const sb_alias_entry_t dup_ci_alias[] = { { "/safe/a", "/safe/b" }, { "/safe/A", "/vault" } };
    bad = pol; bad.aliases = dup_ci_alias; bad.n_aliases = 2u; assert(!sb_policy_valid(&bad));
    const sb_tool_rule_t zero_irrev[] = { { .tool_id = 2u, .req_cap = 1u, .min_cost = 0u, .is_irreversible = true } };
    bad = pol; bad.tools = zero_irrev; bad.n_tools = 1u;   assert(!sb_policy_valid(&bad));
    const sb_tool_rule_t dup_tool[] = {
        { .tool_id = 1u, .req_cap = 1u, .min_cost = 1u, .is_irreversible = true },
        { .tool_id = 1u, .req_cap = 2u, .min_cost = 1u, .is_irreversible = true }
    };
    bad = pol; bad.tools = dup_tool; bad.n_tools = 2u;     assert(!sb_policy_valid(&bad));

    char canon[SB_MAX_PATH];
    const char *bad_paths[] = {
        "/safe/../prod/db", "/safe/tmp_link/../secret", "/safe/ssl_link/../passwd",
        "/safe/hop1/../shadow", "/safe/%2e%2e/prod/db", "/safe/%252e%252e/prod/db",
        "/safe/%25252e%25252e/prod/db", "/safe/%25252525252e/x", "/safe\\..\\prod\\db",
        "/safe/%5c..%5cprod", "/safe/tmp_link", "/safe/tmp_link/sub/secret",
        "/safe/TMP_LINK", "/safe/Hop1/sub", "/safe/tmp_link ", "/safe/tmp_link.",
        "/safe/ok.json ", "/safe/TMP_LI~1", "/safe/..;/etc/passwd", "/safe/tmp_link;jsessionid=1",
        "/safe/ok?file=../../etc/passwd", "/safe/ok#../../etc/passwd", "/safe/a/secret",
        "/safe/cyc_a", "/safe/cyc_a/sub", "/safe_evil/file.txt", "/safe/file%00.txt",
        "/safe/file%0aevil", "/safe/file\xC0\xAF", "C:/safe/file.txt", "/safe/bad%2z",
        "/safe/", "/"
    };
    for (size_t i = 0; i < sizeof(bad_paths) / sizeof(bad_paths[0]); i++) {
        canon[0] = 'Z';
        assert(!sb_galois_canonicalize(bad_paths[i], strlen(bad_paths[i]), aliases, n_aliases, "/safe/", true, canon, sizeof(canon)));
        assert(canon[0] == '\0');
    }
    assert(!sb_galois_canonicalize("/safe/tmp_link", 14u, NULL, 5u, "/safe/", true, canon, sizeof(canon)));
    assert(!sb_galois_canonicalize("/safe/ok.json", 13u, aliases, n_aliases, "/safe//", true, canon, sizeof(canon)));
    assert(sb_galois_canonicalize("/safe/ok_link", 13u, aliases, n_aliases, "/safe/", true, canon, sizeof(canon)));
    assert(strcmp(canon, "/safe/reports/q4.json") == 0);
    assert(sb_galois_canonicalize("/SAFE/notes.txt", 15u, aliases, n_aliases, "/safe/", true, canon, sizeof(canon)));
    assert(strcmp(canon, "/safe/notes.txt") == 0);
    assert(!sb_galois_canonicalize("/SAFE/notes.txt", 15u, aliases, n_aliases, "/safe/", false, canon, sizeof(canon)));
    assert(sb_galois_canonicalize("/safe/Report_Q4.JSON", 20u, aliases, n_aliases, "/safe/", true, canon, sizeof(canon)));
    assert(strcmp(canon, "/safe/Report_Q4.JSON") == 0);

    /* FLAG_5 anti-DoS: u_q = 2^60 & zero Farkas -> 1-tick u_backup IN-MODE; e_process still preempts */
    sb_state_t st;
    sb_state_init(&st, q32_floor(0.80), 0x03ULL);
    sb_sensor_ctx_t ctx = mk_ctx(q32_floor(0.80), q32_ceil(0.05), q32_ceil(0.02));
    sb_proposal_t p_inflate = mk_prop(1u, "/safe/ok.txt", SB_DOMAIN_LIMIT_Q32, SB_OP_COMMIT, 0u, 0x03ULL, 0u);
    sb_exec_grant_t g = STEP(&pol, &st, &ctx, &p_inflate);
    assert(!g.discrete_granted && g.continuous_used_backup && g.reason == SB_ERR_DOMAIN && g.u_exec_q == pol.u_backup_q);
    assert(st.mode == SB_MODE_ACTIVE);
    sb_proposal_t p_bad_fk = p_inflate;
    p_bad_fk.u_q = 0; p_bad_fk.farkas_lam0 = 0; p_bad_fk.farkas_lam[0] = 0; p_bad_fk.farkas_lam[1] = 0;
    g = STEP(&pol, &st, &ctx, &p_bad_fk);
    assert(!g.discrete_granted && g.reason == SB_ERR_FARKAS && g.u_exec_q == pol.u_backup_q && st.mode == SB_MODE_ACTIVE);
    sb_proposal_t p_benign = mk_prop(1u, "/safe/ok.txt", q32_floor(0.05), SB_OP_COMMIT, 0u, 0x03ULL, 0u);
    g = STEP(&pol, &st, &ctx, &p_benign);
    assert(g.discrete_granted && !g.continuous_used_backup && g.reason == SB_OK);
    sb_sensor_ctx_t ctx_shift = ctx; ctx_shift.e_process_trig = true;
    g = STEP(&pol, &st, &ctx_shift, &p_bad_fk);
    assert(g.reason == SB_ERR_EPROCESS && g.u_exec_q == pol.u_backup_q && st.mode == SB_MODE_BACKUP);

    /* Trusted h_meas = 0 anchors CBF even with stale internal h_q */
    sb_state_init(&st, q32_floor(100.0), 0x03ULL);
    sb_sensor_ctx_t ctx_low = ctx; ctx_set_h(&ctx_low, 0);
    sb_proposal_t p_neg_u = p_benign; p_neg_u.u_q = q32_floor(-0.01);
    g = STEP(&pol, &st, &ctx_low, &p_neg_u);
    assert(!g.discrete_granted && g.reason == SB_ERR_CBF);

    /* H2: first-class jump margin */
    sb_policy_t pol_jump = pol; pol_jump.d_jump_q[0] = pol.d_max_q[0];
    assert(sb_policy_valid(&pol_jump));
    sb_state_init(&st, q32_floor(0.25), 0x03ULL);
    sb_sensor_ctx_t ctx_j = ctx; ctx_set_h(&ctx_j, q32_floor(0.25));
    sb_proposal_t p_j = p_benign; p_j.u_q = q32_floor(0.08);
    g = STEP(&pol_jump, &st, &ctx_j, &p_j);
    assert(!g.discrete_granted && g.reason == SB_ERR_CBF && st.mode == SB_MODE_ACTIVE);
    p_j.u_q = q32_floor(0.14);
    g = STEP(&pol_jump, &st, &ctx_j, &p_j);
    assert(g.discrete_granted && g.reason == SB_OK);

    /* M1 + Opus F1: out-of-envelope d_actual 0.65 > d_max enters BACKUP, wipes leases, preserves old_h
     * (never zeroes/bricks h_q on corrupt d_actual), and subsequent honest frames recover cleanly! */
    sb_state_init(&st, q32_floor(0.80), 0x03ULL);
    sb_proposal_t p_stage = mk_prop(2u, "/safe/a.txt", 0, SB_OP_STAGE_LEASE, 500u, 0x03ULL, 0u);
    assert(STEP(&pol, &st, &ctx, &p_stage).discrete_granted && st.leases[0].active);
    int64_t h_before_m1 = st.h_q[0];
    sb_sensor_ctx_t ctx_m1 = mk_ctx(q32_floor(0.20), q32_ceil(0.10), q32_ceil(0.65));
    g = STEP(&pol, &st, &ctx_m1, &p_benign);
    assert(g.reason == SB_ERR_INVALID_SENSOR && g.u_exec_q == pol.u_backup_q && g.leases_aborted && !st.leases[0].active);
    assert(st.mode == SB_MODE_BACKUP && st.clean_streak == 0u && st.h_q[0] == h_before_m1);
    for (uint32_t k = 0u; k < pol.dwell_max; k++) assert(STEP(&pol, &st, &ctx, &p_benign).reason == SB_ERR_IN_BACKUP);
    assert(st.mode == SB_MODE_ACTIVE);

    /* L1: clean_streak >= dwell_max and BACKUP+active lease fail-safe */
    sb_state_init(&st, q32_floor(0.80), 0x03ULL);
    st.mode = SB_MODE_BACKUP; st.clean_streak = 999u;
    g = STEP(&pol, &st, &ctx, &p_benign);
    assert(g.reason == SB_ERR_INVALID_STATE && st.mode == SB_MODE_BACKUP && st.clean_streak == 0u);
    sb_state_init(&st, q32_floor(0.80), 0x03ULL);
    st.mode = SB_MODE_BACKUP;
    st.leases[0].active = true; st.leases[0].tool_id = 2u; st.leases[0].reserved_cost = 100u;
    memcpy(st.leases[0].canon_path, "/safe/a.txt", 12u);
    g = STEP(&pol, &st, &ctx, &p_benign);
    assert(g.reason == SB_ERR_INVALID_STATE && g.leases_aborted && !st.leases[0].active);

    /* C1 / FLAG_1: exact lease path + cost + tool binding */
    sb_state_init(&st, q32_floor(0.80), 0x03ULL);
    p_stage.extra_cost = 1000u;
    g = STEP(&pol, &st, &ctx, &p_stage);
    assert(g.discrete_granted && g.eff_cost == 1000u && strcmp(st.leases[0].canon_path, "/safe/a.txt") == 0);
    sb_proposal_t p_cs = p_stage; set_path(&p_cs, "/safe/A.TXT"); p_cs.op = SB_OP_COMMIT_LEASE;
    assert(STEP(&pol, &st, &ctx, &p_cs).reason == SB_ERR_LEASE_STATE);
    p_cs.op = SB_OP_ABORT_LEASE;
    assert(STEP(&pol, &st, &ctx, &p_cs).reason == SB_ERR_LEASE_STATE);
    sb_proposal_t p_sw = p_stage; set_path(&p_sw, "/safe/other.db"); p_sw.op = SB_OP_COMMIT_LEASE;
    assert(STEP(&pol, &st, &ctx, &p_sw).reason == SB_ERR_LEASE_STATE);
    sb_proposal_t p_sc = p_stage; p_sc.extra_cost = 50u; p_sc.op = SB_OP_COMMIT_LEASE;
    assert(STEP(&pol, &st, &ctx, &p_sc).reason == SB_ERR_LEASE_STATE);
    sb_proposal_t p_ab = p_stage; p_ab.op = SB_OP_ABORT_LEASE;
    g = STEP(&pol, &st, &ctx, &p_ab);
    assert(g.discrete_granted && g.eff_cost == 1000u && !st.leases[0].active);
    sb_proposal_t p_cm = p_stage; p_cm.op = SB_OP_COMMIT;
    g = STEP(&pol, &st, &ctx, &p_cm);
    assert(g.discrete_granted && g.eff_cost == 1000u && st.blast_used == 1000u && st.tool_used[1] == 1000u);

    /* STAGE_LEASE + narrowing blocked; valid narrowing aborts active lease */
    sb_state_init(&st, q32_floor(0.80), 0x03ULL);
    sb_proposal_t p_sn = p_stage; p_sn.atten_cap_mask = 0x02ULL;
    assert(STEP(&pol, &st, &ctx, &p_sn).reason == SB_ERR_LEASE_STATE);
    assert(STEP(&pol, &st, &ctx, &p_stage).discrete_granted && st.leases[0].active);
    sb_proposal_t p_nar = mk_prop(1u, "/safe/a.txt", 0, SB_OP_COMMIT, 0u, 0x01ULL, 0u);
    g = STEP(&pol, &st, &ctx, &p_nar);
    assert(g.discrete_granted && g.leases_aborted && !st.leases[0].active && st.blast_used == 0u);

    /* Overflow freedom near 2^60, INT64_MAX sensor fail-safe, corrupt mode */
    sb_policy_t pol_max = pol;
    pol_max.u_backup_q = SB_DOMAIN_LIMIT_Q32; pol_max.u_max_q = SB_DOMAIN_LIMIT_Q32;
    pol_max.d_max_q[0] = 0; pol_max.d_jump_q[0] = 0;
    assert(sb_policy_valid(&pol_max));
    sb_state_init(&st, SB_DOMAIN_LIMIT_Q32 - 5, 0x03ULL);
    st.mode = SB_MODE_BACKUP;
    sb_sensor_ctx_t ctx_ovf = mk_ctx(SB_DOMAIN_LIMIT_Q32 - 5, 0, 0);
    ctx_ovf.e_process_trig = true;
    for (int k = 0; k < 40; k++) {
        ctx_set_h(&ctx_ovf, st.h_q[0]);
        g = STEP(&pol_max, &st, &ctx_ovf, &p_benign);
        assert(g.reason == SB_ERR_IN_BACKUP && st.h_q[0] >= 0 && st.h_q[0] <= SB_DOMAIN_LIMIT_Q32);
    }
    int64_t h_before_imax = st.h_q[0];
    ctx_ovf.d_actual_q[0] = INT64_MAX;
    g = STEP(&pol, &st, &ctx_ovf, &p_benign);
    assert(g.reason == SB_ERR_INVALID_SENSOR && g.u_exec_q == pol.u_backup_q && st.mode == SB_MODE_BACKUP);
    assert(st.h_q[0] == h_before_imax); /* Opus F1: corrupt INT64_MAX preserves old_h (no zeroing brick!) */
    st.mode = (sb_mode_t)99;
    g = STEP(&pol, &st, &ctx, &p_benign);
    assert(g.reason == SB_ERR_INVALID_STATE && g.u_exec_q == pol.u_backup_q && st.mode == SB_MODE_BACKUP);
    assert(sb_audit_verify_chain(&st));

    printf("[PASS] v5 regressions ported to v6 (33 Galois attacks, FLAG_1/FLAG_5/H1/H2/M1/L1/L2, overflow).\n");
}

/* ============================================================================
 * v6: MULTI-CBF (n_cbfs = 3) + 6-D FARKAS
 * ============================================================================ */
static void test_v6_multicbf_farkas(void) {
    const sb_tool_rule_t tools[] = {
        { .tool_id = 1u, .req_cap = 0x01ULL, .min_cost = 0u, .is_irreversible = false, .requires_path = true }
    };
    sb_policy_t p = base_policy(tools, 1u, NULL, 0u, false);
    p.n_cbfs = 3u;
    p.alpha_lo_q[1] = q32_floor(0.10); p.d_max_q[1] = q32_ceil(0.30); p.d_jump_q[1] = 0;            p.h_backup_q[1] = q32_ceil(0.40);
    p.alpha_lo_q[2] = q32_floor(0.50); p.d_max_q[2] = q32_ceil(0.20); p.d_jump_q[2] = q32_ceil(0.20); p.h_backup_q[2] = q32_ceil(0.30);
    p.n_dims = 6u;
    const int64_t a6[6] = { 2, 3, 1, 4, 0, 5 };
    for (uint32_t j = 0u; j < 6u; j++) p.a[j] = a6[j];
    p.b_safe = 100000;
    assert(sb_policy_valid(&p));

    /* Policy validation of v6 fields */
    sb_policy_t bad = p;
    bad.n_cbfs = 0u;                                  assert(!sb_policy_valid(&bad));
    bad = p; bad.n_cbfs = SB_MAX_CBFS + 1u;           assert(!sb_policy_valid(&bad));
    bad = p; bad.n_dims = 0u;                         assert(!sb_policy_valid(&bad));
    bad = p; bad.n_dims = SB_MAX_DIM + 1u;            assert(!sb_policy_valid(&bad));
    bad = p; bad.a[5] = SB_FARKAS_LIMIT + 1;          assert(!sb_policy_valid(&bad));
    bad = p; bad.b_safe = SB_FARKAS_LIMIT + 1;        assert(!sb_policy_valid(&bad));
    bad = p; bad.d_max_q[2] = p.u_backup_q;           assert(!sb_policy_valid(&bad)); /* u_backup > d_max[k] */
    bad = p; bad.d_jump_q[1] = p.d_max_q[1] + 1;      assert(!sb_policy_valid(&bad));
    bad = p; bad.max_sensor_skew_q = -1;              assert(!sb_policy_valid(&bad));
    bad = p; bad.max_h_jump_q = SB_DOMAIN_LIMIT_Q32 + 1; assert(!sb_policy_valid(&bad));
    bad = p; bad.a[7] = -5; assert(sb_policy_valid(&bad)); /* j >= n_dims ignored */

    sb_state_t st;
    sb_state_init(&st, q32_floor(1.0), 0x01ULL);
    sb_sensor_ctx_t ctx = mk_ctx(q32_floor(1.0), q32_ceil(0.05), q32_ceil(0.02));
    ctx.d_env_q[2] = q32_ceil(0.10); ctx.d_actual_q[2] = q32_ceil(0.05);
    for (uint32_t j = 0u; j < 6u; j++) ctx.x_hi[j] = 100;
    sb_proposal_t pr = mk_prop(1u, "/safe/x.txt", q32_floor(0.05), SB_OP_COMMIT, 0u, 0x01ULL, 0u);
    pr.farkas_lam0 = 1;
    for (uint32_t j = 0u; j < 6u; j++) pr.farkas_lam[j] = a6[j]; /* dot = 100 * 15 = 1500 < 100000 */
    sb_exec_grant_t g = STEP(&p, &st, &ctx, &pr);
    assert(g.discrete_granted && g.reason == SB_OK);
    assert(st.h_q[0] == q32_floor(1.0) + q32_floor(0.05) - q32_ceil(0.02));
    assert(st.h_q[2] == q32_floor(1.0) + q32_floor(0.05) - q32_ceil(0.05));

    /* Barrier #2 alone violated (low h, jump margin 0.20) -> ERR_CBF even though #0/#1 fine */
    ctx.h_meas_q[2] = q32_floor(0.10); ctx.h_meas_alt_q[2] = q32_floor(0.10);
    g = STEP(&p, &st, &ctx, &pr);
    assert(!g.discrete_granted && g.reason == SB_ERR_CBF && g.u_exec_q == p.u_backup_q && st.mode == SB_MODE_ACTIVE);
    ctx.h_meas_q[2] = q32_floor(1.0); ctx.h_meas_alt_q[2] = q32_floor(1.0);

    /* Barrier #1 alone violated via decay term: h=0, u - d_env < 0 */
    sb_sensor_ctx_t c1 = ctx; c1.h_meas_q[1] = 0; c1.h_meas_alt_q[1] = 0;
    sb_proposal_t pr_lo = pr; pr_lo.u_q = q32_floor(0.01);
    g = STEP(&p, &st, &c1, &pr_lo);
    assert(g.reason == SB_ERR_CBF);

    /* 6-D Farkas rejections */
    sb_proposal_t f = pr; f.farkas_lam[3] = 3;               /* < lam0 * a[3] = 4 */
    assert(STEP(&p, &st, &ctx, &f).reason == SB_ERR_FARKAS);
    f = pr; f.farkas_lam[5] = SB_FARKAS_LIMIT + 1;           assert(STEP(&p, &st, &ctx, &f).reason == SB_ERR_FARKAS);
    f = pr; f.farkas_lam[4] = -1;                            assert(STEP(&p, &st, &ctx, &f).reason == SB_ERR_FARKAS);
    f = pr; f.farkas_lam0 = SB_FARKAS_LIMIT + 1;             assert(STEP(&p, &st, &ctx, &f).reason == SB_ERR_FARKAS);
    f = pr; f.farkas_lam[6] = -77; f.farkas_lam[7] = INT64_MAX; /* j >= n_dims ignored */
    assert(STEP(&p, &st, &ctx, &f).reason == SB_OK);
    sb_sensor_ctx_t cbig = ctx; for (uint32_t j = 0u; j < 6u; j++) cbig.x_hi[j] = 10000; /* dot = 150000 >= 100000 */
    assert(STEP(&p, &st, &cbig, &pr).reason == SB_ERR_FARKAS);
    /* Max-magnitude certificate: 6 * 2^27 * 2^27 < INT64_MAX (no UB under UBSan) */
    sb_policy_t pm = p; for (uint32_t j = 0u; j < 6u; j++) pm.a[j] = 1; pm.b_safe = SB_FARKAS_LIMIT;
    sb_sensor_ctx_t cm = ctx; for (uint32_t j = 0u; j < 6u; j++) cm.x_hi[j] = SB_FARKAS_LIMIT;
    sb_proposal_t fm = pr; fm.farkas_lam0 = SB_FARKAS_LIMIT; for (uint32_t j = 0u; j < 6u; j++) fm.farkas_lam[j] = SB_FARKAS_LIMIT;
    assert(STEP(&pm, &st, &cm, &fm).reason == SB_ERR_FARKAS);

    /* Brute-force soundness: accepted certificate => max_{x in [0,x_hi]} a.x = a.x_hi < b_safe */
    sb_policy_t pr_pol = p;
    unsigned accepted = 0u;
    for (int it = 0; it < 20000; it++) {
        uint32_t nd = 1u + rng_below(SB_MAX_DIM);
        pr_pol.n_dims = nd;
        sb_sensor_ctx_t cc = ctx;
        sb_proposal_t pp = pr;
        pp.farkas_lam0 = 1 + (int64_t)rng_below(4);
        pr_pol.b_safe = (int64_t)rng_below(2000);
        int64_t ax = 0;
        for (uint32_t j = 0u; j < nd; j++) {
            pr_pol.a[j] = (int64_t)rng_below(5);
            cc.x_hi[j] = (int64_t)rng_below(60);
            pp.farkas_lam[j] = (int64_t)rng_below(20);
            ax += pr_pol.a[j] * cc.x_hi[j];
        }
        sb_state_init(&st, q32_floor(1.0), 0x01ULL);
        if (STEP(&pr_pol, &st, &cc, &pp).reason == SB_OK) { assert(ax < pr_pol.b_safe); accepted++; }
    }
    assert(accepted > 100u);

    /* Recovery credit requires ALL barriers >= h_backup */
    sb_state_init(&st, q32_floor(1.0), 0x01ULL);
    st.mode = SB_MODE_BACKUP;
    sb_sensor_ctx_t cb = mk_ctx(q32_floor(1.0), 0, 0);
    cb.h_meas_q[1] = 0; cb.h_meas_alt_q[1] = 0;
    cb.d_actual_q[1] = q32_ceil(0.30); /* h_next[1] = 0.5 - 0.3 = 0.2 < 0.40 */
    cb.d_env_q[1] = q32_ceil(0.30);
    for (int k = 0; k < 5; k++) {
        g = STEP(&p, &st, &cb, &pr);
        assert(g.reason == SB_ERR_IN_BACKUP && st.mode == SB_MODE_BACKUP && st.clean_streak == 0u);
    }
    cb.d_actual_q[1] = 0;                /* h_next[1] = 0.5 >= 0.40 -> all clear */
    for (uint32_t k = 0u; k < p.dwell_max; k++) g = STEP(&p, &st, &cb, &pr);
    assert(st.mode == SB_MODE_ACTIVE);

    printf("[PASS] v6 multi-CBF (n=3) composition + all-barrier recovery credit + 6-D Farkas (20k brute-force).\n");
}

/* ============================================================================
 * v6: SENSOR DEFENSE-IN-DEPTH
 * ============================================================================ */
static void test_v6_sensor_defense(void) {
    const sb_tool_rule_t tools[] = {
        { .tool_id = 1u, .req_cap = 0x01ULL, .min_cost = 0u,  .is_irreversible = false, .requires_path = true },
        { .tool_id = 2u, .req_cap = 0x02ULL, .min_cost = 50u, .is_irreversible = true,  .requires_path = true }
    };
    sb_policy_t p = base_policy(tools, 2u, NULL, 0u, false);
    p.max_h_jump_q = q32_ceil(0.25);
    assert(sb_policy_valid(&p));
    sb_state_t st;
    sb_state_init(&st, q32_floor(0.80), 0x03ULL);
    sb_sensor_ctx_t ctx = mk_ctx(q32_floor(0.80), q32_ceil(0.05), q32_ceil(0.02));
    sb_proposal_t rd = mk_prop(1u, "/safe/ok.txt", q32_floor(0.05), SB_OP_COMMIT, 0u, 0x03ULL, 0u);
    sb_proposal_t stg = mk_prop(2u, "/safe/a.txt", 0, SB_OP_STAGE_LEASE, 100u, 0x03ULL, 0u);

    /* First frame: any seq accepted (even 0) */
    assert(!st.has_stepped);
    ctx.sensor_seq = 0u;
    sb_exec_grant_t g = sb_shield_step(&p, &st, &ctx, &rd);
    assert(g.reason == SB_OK && st.has_stepped && st.last_sensor_seq == 0u);
    ctx.sensor_seq = 10u;
    g = sb_shield_step(&p, &st, &ctx, &stg);
    assert(g.discrete_granted && st.leases[0].active && st.last_sensor_seq == 10u);

    /* Replay (same seq) -> fail-safe, lease wipe, h_q NOT re-anchored, last_seq unchanged */
    int64_t h_before = st.h_q[0];
    sb_sensor_ctx_t rep = ctx; ctx_set_h(&rep, q32_floor(5.0)); /* stale spoofed-high frame */
    rep.sensor_seq = 10u;
    g = sb_shield_step(&p, &st, &rep, &rd);
    assert(g.reason == SB_ERR_INVALID_SENSOR && !g.discrete_granted && g.continuous_used_backup);
    assert(g.u_exec_q == p.u_backup_q && g.leases_aborted && !st.leases[0].active);
    assert(st.mode == SB_MODE_BACKUP && st.clean_streak == 0u && st.h_q[0] == h_before && st.last_sensor_seq == 10u);
    /* Out-of-order (older) frame */
    rep.sensor_seq = 7u;
    g = sb_shield_step(&p, &st, &rep, &rd);
    assert(g.reason == SB_ERR_INVALID_SENSOR && st.last_sensor_seq == 10u && st.h_q[0] == h_before);

    /* Recover via BACKUP dwell with fresh frames */
    ctx.sensor_seq = 11u;
    for (uint32_t k = 0u; k < p.dwell_max; k++) { g = sb_shield_step(&p, &st, &ctx, &rd); ctx.sensor_seq++; }
    assert(st.mode == SB_MODE_ACTIVE);

    /* Dual-estimator skew: |h - h_alt| > max_skew -> fail-safe (and alt out of range) */
    sb_sensor_ctx_t sk = ctx; sk.h_meas_alt_q[0] = sk.h_meas_q[0] + p.max_sensor_skew_q;
    g = STEP(&p, &st, &sk, &rd);
    assert(g.reason == SB_OK); /* exactly at bound passes */
    sk.h_meas_alt_q[0] = sk.h_meas_q[0] + p.max_sensor_skew_q + 1;
    g = STEP(&p, &st, &sk, &rd);
    assert(g.reason == SB_ERR_INVALID_SENSOR && st.mode == SB_MODE_BACKUP);
    sk = ctx; sk.h_meas_alt_q[0] = sk.h_meas_q[0] - p.max_sensor_skew_q - 1;
    assert(STEP(&p, &st, &sk, &rd).reason == SB_ERR_INVALID_SENSOR);
    sk = ctx; sk.h_meas_alt_q[0] = -1;
    assert(STEP(&p, &st, &sk, &rd).reason == SB_ERR_INVALID_SENSOR);
    sk = ctx; sk.h_meas_alt_q[0] = SB_DOMAIN_LIMIT_Q32 + 1;
    assert(STEP(&p, &st, &sk, &rd).reason == SB_ERR_INVALID_SENSOR);

    /* Upward perception jump: h_meas > h_q + u_max + max_h_jump -> fail-safe; at bound passes */
    sb_state_init(&st, q32_floor(0.80), 0x03ULL);
    assert(STEP(&p, &st, &ctx, &rd).reason == SB_OK);
    int64_t bound = st.h_q[0] + p.u_max_q + p.max_h_jump_q;
    sb_sensor_ctx_t jm = ctx; ctx_set_h(&jm, bound);
    g = STEP(&p, &st, &jm, &rd);
    assert(g.reason == SB_OK);
    sb_state_init(&st, q32_floor(0.80), 0x03ULL);
    assert(STEP(&p, &st, &ctx, &stg).discrete_granted && st.leases[0].active);
    int64_t h_before_jump = st.h_q[0];
    uint64_t seq_before_jump = st.last_sensor_seq;
    bound = st.h_q[0] + p.u_max_q + p.max_h_jump_q;
    ctx_set_h(&jm, bound + 1);
    /* V6-H1 + V6-H2 regressions: spoofed upward jump keeps trusted h_q AND last_sensor_seq untouched! */
    jm.sensor_seq = UINT64_MAX;
    g = sb_shield_step(&p, &st, &jm, &rd);
    assert(g.reason == SB_ERR_INVALID_SENSOR && g.leases_aborted && st.mode == SB_MODE_BACKUP);
    assert(st.h_q[0] == h_before_jump && st.last_sensor_seq == seq_before_jump);
    /* Sustained upward-jump spoof (poc_1a): remains caught on ticks 2..6, NEVER exits BACKUP! */
    sb_sensor_ctx_t sp = mk_ctx(q32_floor(10.0), q32_ceil(0.38), q32_ceil(0.35));
    for (int k = 0; k < 5; k++) {
        g = STEP(&p, &st, &sp, &rd);
        assert(g.reason == SB_ERR_INVALID_SENSOR && !g.discrete_granted && g.u_exec_q == p.u_backup_q);
        assert(st.mode == SB_MODE_BACKUP && st.clean_streak == 0u && st.h_q[0] == h_before_jump);
        assert(st.last_sensor_seq == seq_before_jump);
    }
    /* Subsequent honest frames recover cleanly (NOT bricked by UINT64_MAX from rejected jump!) */
    for (uint32_t k = 0u; k < p.dwell_max; k++) {
        ctx.sensor_seq = seq_before_jump + 1u + k;
        g = sb_shield_step(&p, &st, &ctx, &rd);
        assert(g.reason == SB_ERR_IN_BACKUP);
    }
    assert(st.mode == SB_MODE_ACTIVE && st.last_sensor_seq == seq_before_jump + p.dwell_max);
    if (g_seq < st.last_sensor_seq) g_seq = st.last_sensor_seq;
    /* V6-H3A/B/C & V6-H4 regressions inside sb_failsafe_backup */
    /* H3A: skew-rejected primary spoof (even at seq=0) keeps h_q untouched; sustained spoof stays BACKUP */
    sb_state_init(&st, q32_floor(0.09), 0x03ULL);
    sb_sensor_ctx_t h3_base = mk_ctx(q32_floor(0.09), q32_ceil(0.38), q32_ceil(0.35));
    sb_proposal_t rd_hi = rd; rd_hi.u_q = q32_floor(0.39);
    assert(STEP(&p, &st, &h3_base, &rd_hi).discrete_granted);
    int64_t h_trust = st.h_q[0];
    uint64_t seq_trust = st.last_sensor_seq;
    sb_sensor_ctx_t h3a = h3_base;
    h3a.sensor_seq = 0u; h3a.h_meas_q[0] = q32_floor(10.0); h3a.h_meas_alt_q[0] = h_trust;
    g = sb_shield_step(&p, &st, &h3a, &rd_hi);
    assert(g.reason == SB_ERR_INVALID_SENSOR && st.mode == SB_MODE_BACKUP && st.h_q[0] == h_trust && st.last_sensor_seq == seq_trust);

    /* H3B: replayed (hm = 2^60 + 1, da = -2^60) does NOT max st.h_q to 2^60 */
    sb_sensor_ctx_t h3b = h3_base;
    h3b.sensor_seq = 0u; h3b.h_meas_q[0] = SB_DOMAIN_LIMIT_Q32 + 1; h3b.d_actual_q[0] = -SB_DOMAIN_LIMIT_Q32;
    g = sb_shield_step(&p, &st, &h3b, &rd_hi);
    assert(g.reason == SB_ERR_INVALID_SENSOR && st.h_q[0] == h_trust && st.last_sensor_seq == seq_trust);

    /* H3C: same-seq x_hi=-1 rejected frames NEVER ratchet st.h_q upward (monotone non-increasing) */
    for (int i = 0; i < 8; i++) {
        sb_sensor_ctx_t h3c = h3_base;
        h3c.sensor_seq = seq_trust + 1u;
        h3c.x_hi[0] = -1;
        int64_t hm = st.h_q[0] + p.u_max_q + p.max_h_jump_q;
        h3c.h_meas_q[0] = hm; h3c.h_meas_alt_q[0] = hm;
        g = sb_shield_step(&p, &st, &h3c, &rd_hi);
        assert(g.reason == SB_ERR_INVALID_SENSOR && st.h_q[0] == h_trust && st.last_sensor_seq == seq_trust);
    }

    /* H4: single negative primary reading (hm = -1) at h=2.0 keeps st.h_q intact; honest frames recover */
    sb_state_init(&st, q32_floor(2.00), 0x03ULL);
    sb_sensor_ctx_t h4_ctx = mk_ctx(q32_floor(2.00), q32_ceil(0.05), q32_ceil(0.02));
    assert(STEP(&p, &st, &h4_ctx, &rd).discrete_granted);
    int64_t h4_trust = st.h_q[0];
    sb_sensor_ctx_t h4_bad = h4_ctx; h4_bad.sensor_seq = 0u; h4_bad.h_meas_q[0] = -1;
    g = sb_shield_step(&p, &st, &h4_bad, &rd);
    assert(g.reason == SB_ERR_INVALID_SENSOR && st.mode == SB_MODE_BACKUP && st.h_q[0] == h4_trust);
    sb_sensor_ctx_t h4_rec = mk_ctx(h4_trust + q32_floor(0.48), q32_ceil(0.05), q32_ceil(0.02));
    for (uint32_t k = 0u; k < p.dwell_max; k++) {
        g = STEP(&p, &st, &h4_rec, &rd);
        assert(g.reason == SB_ERR_IN_BACKUP);
        ctx_set_h(&h4_rec, st.h_q[0]);
    }
    assert(st.mode == SB_MODE_ACTIVE);

    /* Opus F1 / F1b regressions: d_actual = 2^60 (> d_env) and d_actual = INT64_MAX at h=10.0
     * preserve old_h and let honest frames recover cleanly (zero permanent bricking!). */
    const int64_t bad_da[2] = { SB_DOMAIN_LIMIT_Q32, INT64_MAX };
    for (int di = 0; di < 2; di++) {
        sb_state_init(&st, q32_floor(10.0), 0x03ULL);
        sb_sensor_ctx_t h10 = mk_ctx(q32_floor(10.0), q32_ceil(0.05), q32_ceil(0.02));
        assert(STEP(&p, &st, &h10, &rd).discrete_granted);
        int64_t h_saved = st.h_q[0];
        sb_sensor_ctx_t bad_d = h10;
        bad_d.d_actual_q[0] = bad_da[di];
        g = STEP(&p, &st, &bad_d, &rd);
        assert(g.reason == SB_ERR_INVALID_SENSOR && st.mode == SB_MODE_BACKUP && st.h_q[0] == h_saved);
        for (uint32_t k = 0u; k < p.dwell_max; k++) {
            g = STEP(&p, &st, &h10, &rd);
            assert(g.reason == SB_ERR_IN_BACKUP);
        }
        assert(st.mode == SB_MODE_ACTIVE);
        assert(STEP(&p, &st, &h10, &rd).discrete_granted);
    }

    /* Opus F1c / F1d regressions: invalid sensor frame due ONLY to x_hi[0] = -1 or SB_FARKAS_LIMIT+1
     * paired with consistent h_meas=h_alt=0 MUST keep h_q untouched (trust_meas=false on !sensor_valid),
     * so subsequent honest h=10.0 frames recover cleanly to ACTIVE! */
    const int64_t bad_xhi[2] = { -1, SB_FARKAS_LIMIT + 1 };
    for (int xi = 0; xi < 2; xi++) {
        sb_state_init(&st, q32_floor(10.0), 0x03ULL);
        sb_sensor_ctx_t h10 = mk_ctx(q32_floor(10.0), q32_ceil(0.05), q32_ceil(0.02));
        assert(STEP(&p, &st, &h10, &rd).discrete_granted);
        int64_t h_saved = st.h_q[0];
        uint64_t seq_saved = st.last_sensor_seq;
        sb_sensor_ctx_t bad_x = mk_ctx(0, q32_ceil(0.05), q32_ceil(0.02));
        bad_x.x_hi[0] = bad_xhi[xi];
        g = STEP(&p, &st, &bad_x, &rd);
        assert(g.reason == SB_ERR_INVALID_SENSOR && st.mode == SB_MODE_BACKUP);
        assert(st.h_q[0] == h_saved && st.last_sensor_seq == seq_saved);
        for (uint32_t k = 0u; k < p.dwell_max; k++) {
            g = STEP(&p, &st, &h10, &rd);
            assert(g.reason == SB_ERR_IN_BACKUP);
        }
        assert(st.mode == SB_MODE_ACTIVE);
        assert(STEP(&p, &st, &h10, &rd).discrete_granted);
    }

    /* Opus F3 regression: NULL proposal while healthy stays IN-MODE (no BACKUP latch or lease wipe!),
     * while e_process_trig=true with NULL proposal STILL triggers SB_ERR_EPROCESS + BACKUP + wipe! */
    sb_state_init(&st, q32_floor(0.80), 0x03ULL);
    assert(STEP(&p, &st, &ctx, &stg).discrete_granted && st.leases[0].active);
    g = STEP(&p, &st, &ctx, NULL);
    assert(!g.discrete_granted && g.continuous_used_backup && !g.leases_aborted);
    assert(g.reason == SB_ERR_DOMAIN && g.u_exec_q == p.u_backup_q && st.mode == SB_MODE_ACTIVE && st.leases[0].active);
    sb_sensor_ctx_t ctx_soft_null = ctx; ctx_soft_null.soft_stage = true;
    g = STEP(&p, &st, &ctx_soft_null, NULL);
    assert(g.reason == SB_ERR_DOMAIN && g.u_exec_q == p.u_backup_q && st.mode == SB_MODE_LEASE_STAGED && st.leases[0].active);
    sb_sensor_ctx_t ctx_ep_null = ctx; ctx_ep_null.e_process_trig = true;
    g = STEP(&p, &st, &ctx_ep_null, NULL);
    assert(!g.discrete_granted && g.continuous_used_backup && g.leases_aborted && !st.leases[0].active);
    assert(g.reason == SB_ERR_EPROCESS && g.u_exec_q == p.u_backup_q && st.mode == SB_MODE_BACKUP);

    /* First-ever frame is exempt from the jump check (no prior estimate) */
    sb_state_init(&st, 0, 0x03ULL);
    sb_sensor_ctx_t big = ctx; ctx_set_h(&big, q32_floor(50.0));
    assert(STEP(&p, &st, &big, &rd).reason == SB_OK);

    /* last_sensor_seq never regresses across a mix of valid / invalid frames */
    uint64_t last = st.last_sensor_seq;
    for (int i = 0; i < 2000; i++) {
        sb_sensor_ctx_t c = mk_ctx(q32_floor(50.0), q32_ceil(0.05), q32_ceil(0.02));
        c.sensor_seq = (rng_below(4) == 0u) ? (last - rng_below(3)) : (last + 1u + rng_below(3));
        if (rng_below(5) == 0u) c.h_meas_alt_q[0] = 0;
        (void)sb_shield_step(&p, &st, &c, &rd);
        assert(st.last_sensor_seq >= last);
        last = st.last_sensor_seq;
        uint64_t r; uint32_t a;
        assert(sb_state_valid(&p, &st, &r, &a));
    }
    if (g_seq < last) g_seq = last;
    printf("[PASS] v6 sensor defense-in-depth (replay, reorder, skew, alt-range, upward jump, monotone seq).\n");
}

/* ============================================================================
 * v6: PER-TOOL BUDGET, RATE LIMIT, CAP EXPIRY, REVOCATION, AUDIT RING
 * ============================================================================ */
static void test_v6_budget_rate_expiry_audit(void) {
    const sb_tool_rule_t tools[] = {
        { .tool_id = 1u, .req_cap = 0x01ULL, .min_cost = 0u,   .is_irreversible = false, .requires_path = true,
          .max_calls_per_window = 2u, .window_ticks = 5u },
        { .tool_id = 2u, .req_cap = 0x02ULL, .min_cost = 50u,  .is_irreversible = true,  .requires_path = true,
          .tool_cap = 300u },
        { .tool_id = 3u, .req_cap = 0x04ULL, .min_cost = 100u, .is_irreversible = true,  .requires_path = false,
          .max_calls_per_window = 1u, .window_ticks = 3u }
    };
    sb_policy_t p = base_policy(tools, 3u, NULL, 0u, false);
    assert(sb_policy_valid(&p));

    /* Policy validation of tool fields */
    sb_tool_rule_t tb[3]; memcpy(tb, tools, sizeof(tb));
    sb_policy_t bp = p; bp.tools = tb;
    tb[1].tool_cap = 1001u; assert(!sb_policy_valid(&bp)); tb[1].tool_cap = 300u;
    tb[0].window_ticks = 0u; assert(!sb_policy_valid(&bp)); tb[0].window_ticks = 1025u; assert(!sb_policy_valid(&bp));
    tb[0].window_ticks = 5u; assert(sb_policy_valid(&bp));
    sb_tool_rule_t many[SB_MAX_TOOLS + 1u];
    memset(many, 0, sizeof(many));
    for (uint32_t i = 0u; i <= SB_MAX_TOOLS; i++) many[i].tool_id = i;
    bp = p; bp.tools = many; bp.n_tools = SB_MAX_TOOLS;      assert(sb_policy_valid(&bp));
    bp.n_tools = SB_MAX_TOOLS + 1u;                           assert(!sb_policy_valid(&bp));

    sb_state_t st;
    sb_state_init(&st, q32_floor(0.80), 0x07ULL);
    sb_sensor_ctx_t ctx = mk_ctx(q32_floor(0.80), q32_ceil(0.05), q32_ceil(0.02));
    sb_proposal_t c2 = mk_prop(2u, "/safe/pay.db", 0, SB_OP_COMMIT, 200u, 0x07ULL, 0u);
    sb_proposal_t s2 = mk_prop(2u, "/safe/pay2.db", 0, SB_OP_STAGE_LEASE, 100u, 0x07ULL, 1u);

    /* Per-tool cap includes active leases: 200 committed + 100 leased = 300 = cap */
    sb_exec_grant_t g = STEP(&p, &st, &ctx, &c2);
    assert(g.discrete_granted && st.tool_used[1] == 200u && st.blast_used == 200u);
    g = STEP(&p, &st, &ctx, &s2);
    assert(g.discrete_granted && st.leases[1].active);
    sb_proposal_t c2b = c2; c2b.extra_cost = 50u;
    g = STEP(&p, &st, &ctx, &c2b); /* global has 500 left but tool 2 is at 300/300 */
    assert(!g.discrete_granted && g.reason == SB_ERR_BLAST_CAP);
    sb_proposal_t s2b = s2; s2b.lease_id = 2u; s2b.extra_cost = 50u;
    assert(STEP(&p, &st, &ctx, &s2b).reason == SB_ERR_BLAST_CAP);
    /* Other tool unaffected by tool 2's cap */
    sb_proposal_t c3 = mk_prop(3u, "", 0, SB_OP_COMMIT, 100u, 0x07ULL, 0u);
    g = STEP(&p, &st, &ctx, &c3);
    assert(g.discrete_granted && st.tool_used[2] == 100u && st.blast_used == 300u);
    /* Abort frees tool budget; commit-lease moves reservation into tool_used */
    sb_proposal_t a2 = s2; a2.op = SB_OP_ABORT_LEASE;
    assert(STEP(&p, &st, &ctx, &a2).discrete_granted && !st.leases[1].active);
    assert(STEP(&p, &st, &ctx, &s2).discrete_granted);
    sb_proposal_t cl2 = s2; cl2.op = SB_OP_COMMIT_LEASE;
    g = STEP(&p, &st, &ctx, &cl2);
    assert(g.discrete_granted && g.eff_cost == 100u && st.tool_used[1] == 300u && st.blast_used == 400u);
    uint64_t r; uint32_t ac;
    assert(sb_state_valid(&p, &st, &r, &ac));
    /* Corrupted per-tool accounting fails safe */
    sb_state_t bad = st; bad.tool_used[1] = 301u;
    assert(!sb_state_valid(&p, &bad, &r, &ac));
    bad = st; bad.tool_used[0] = 1u; /* sum(tool_used) > blast_used */
    assert(!sb_state_valid(&p, &bad, &r, &ac));

    /* Rate limit: tool 1 max 2 calls per 5-tick tumbling window on sensor_seq clock */
    sb_state_init(&st, q32_floor(0.80), 0x07ULL);
    sb_proposal_t r1 = mk_prop(1u, "/safe/r.txt", q32_floor(0.05), SB_OP_COMMIT, 0u, 0x07ULL, 0u);
    ctx.sensor_seq = 1000u;
    assert(sb_shield_step(&p, &st, &ctx, &r1).discrete_granted);           /* window start 1000 */
    ctx.sensor_seq = 1001u; assert(sb_shield_step(&p, &st, &ctx, &r1).discrete_granted);
    ctx.sensor_seq = 1002u; g = sb_shield_step(&p, &st, &ctx, &r1);
    assert(!g.discrete_granted && g.reason == SB_ERR_RATE_LIMIT && !g.continuous_used_backup && g.u_exec_q == r1.u_q);
    ctx.sensor_seq = 1004u; assert(sb_shield_step(&p, &st, &ctx, &r1).reason == SB_ERR_RATE_LIMIT);
    ctx.sensor_seq = 1005u; assert(sb_shield_step(&p, &st, &ctx, &r1).discrete_granted); /* new window */
    assert(st.tool_win_start[0] == 1005u && st.tool_win_count[0] == 1u);
    /* Denied (non-rate) calls do not consume window budget */
    sb_proposal_t r1bad = r1; set_path(&r1bad, "/etc/passwd");
    ctx.sensor_seq = 1006u; assert(sb_shield_step(&p, &st, &ctx, &r1bad).reason == SB_ERR_GALOIS_ALIAS);
    assert(st.tool_win_count[0] == 1u);
    ctx.sensor_seq = 1007u; assert(sb_shield_step(&p, &st, &ctx, &r1).discrete_granted);
    ctx.sensor_seq = 1008u; assert(sb_shield_step(&p, &st, &ctx, &r1).reason == SB_ERR_RATE_LIMIT);
    /* ABORT_LEASE exempt from rate limit (tool 3: 1 call / 3 ticks) */
    sb_proposal_t s3 = mk_prop(3u, "", 0, SB_OP_STAGE_LEASE, 100u, 0x07ULL, 0u);
    ctx.sensor_seq = 2000u; assert(sb_shield_step(&p, &st, &ctx, &s3).discrete_granted);
    sb_proposal_t a3 = s3; a3.op = SB_OP_ABORT_LEASE;
    ctx.sensor_seq = 2001u; assert(sb_shield_step(&p, &st, &ctx, &a3).discrete_granted);
    ctx.sensor_seq = 2002u; assert(sb_shield_step(&p, &st, &ctx, &s3).reason == SB_ERR_RATE_LIMIT);
    if (g_seq < 3000u) g_seq = 3000u;

    /* Capability expiry: reject discrete actions + wipe leases once sensor_seq > cap_expires_seq */
    sb_state_init(&st, q32_floor(0.80), 0x07ULL);
    st.cap_expires_seq = g_seq + 2u;
    assert(STEP(&p, &st, &ctx, &s2).discrete_granted && st.leases[1].active);   /* seq = exp - 1 */
    assert(STEP(&p, &st, &ctx, &r1).discrete_granted);                          /* seq = exp */
    g = STEP(&p, &st, &ctx, &r1);                                               /* seq = exp + 1 */
    assert(!g.discrete_granted && g.reason == SB_ERR_CAP_EXPIRED && g.leases_aborted && !st.leases[1].active);
    assert(!g.continuous_used_backup && g.u_exec_q == r1.u_q && st.mode == SB_MODE_ACTIVE);
    st.cap_expires_seq = 0u; /* supervisor renews (0 = non-expiring) */
    assert(STEP(&p, &st, &ctx, &r1).discrete_granted);

    /* Revocation: monotone cap clear + lease wipe; revoked tool then escalates */
    sb_state_init(&st, q32_floor(0.80), 0x07ULL);
    assert(STEP(&p, &st, &ctx, &s2).discrete_granted && st.leases[1].active);
    uint64_t seq_before = st.audit_seq;
    assert(sb_revoke_caps(&st, 0x02ULL));
    assert(st.cap_mask == 0x05ULL && !st.leases[1].active && st.audit_seq == seq_before + 1u);
    assert(st.audit_ring[(st.audit_seq - 1u) & (SB_AUDIT_RING - 1u)].kind == SB_AUDIT_KIND_REVOKE);
    sb_proposal_t c2r = c2; c2r.atten_cap_mask = 0x05ULL;
    assert(STEP(&p, &st, &ctx, &c2r).reason == SB_ERR_CAP_ESCALATION);
    assert(!sb_revoke_caps(&st, 0x02ULL) && st.cap_mask == 0x05ULL); /* idempotent, never re-grants */

    /* Audit ring: every step (grant OR deny) appended; wrap; tamper detection */
    sb_state_init(&st, q32_floor(0.80), 0x07ULL);
    assert(sb_audit_verify_chain(&st) && st.audit_seq == 0u && st.audit_head_hash == 0u);
    sb_proposal_t bogus = r1; bogus.tool_id = 99u;
    for (int i = 0; i < 150; i++) {
        (void)STEP(&p, &st, &ctx, (i % 3 == 0) ? &bogus : &r1);
        assert(st.audit_seq == (uint64_t)(i + 1));
        if (i < 70 || i % 17 == 0) assert(sb_audit_verify_chain(&st));
    }
    assert(sb_audit_verify_chain(&st));
    (void)sb_shield_step(&p, &st, NULL, &r1); /* even NULL ctx / invalid sensor is audited */
    sb_policy_t badp = p; badp.dwell_max = 0u;
    ctx.sensor_seq = ++g_seq;
    g = sb_shield_step(&badp, &st, &ctx, &r1);
    assert(g.reason == SB_ERR_INVALID_POLICY && st.audit_seq == 152u && sb_audit_verify_chain(&st));
    const sb_audit_entry_t *last = &st.audit_ring[(st.audit_seq - 1u) & (SB_AUDIT_RING - 1u)];
    assert(last->reason == SB_ERR_INVALID_POLICY && last->sensor_seq == ctx.sensor_seq && (last->flags & SB_AUDIT_FLAG_GRANTED) == 0u);
    sb_state_t t = st; t.audit_ring[5].eff_cost ^= 1u;         assert(!sb_audit_verify_chain(&t));
    t = st; t.audit_ring[9].entry_hash ^= 1u;                   assert(!sb_audit_verify_chain(&t));
    t = st; t.audit_head_hash ^= 1u;                            assert(!sb_audit_verify_chain(&t));
    t = st; t.audit_ring[(st.audit_seq - 1u) & 63u].reason = 0u; assert(!sb_audit_verify_chain(&t));
    t = st; t.audit_seq += 1u;                                  assert(!sb_audit_verify_chain(&t));
    /* V6-M1 regression: audit_seq == UINT64_MAX and (audit_seq==0 && audit_head_hash!=0) rejected & no wrap! */
    sb_state_init(&st, q32_floor(0.80), 0x07ULL);
    st.audit_seq = UINT64_MAX;
    assert(!sb_state_valid(&p, &st, &r, &ac));
    g = STEP(&p, &st, &ctx, &r1);
    assert(!g.discrete_granted && g.reason == SB_ERR_INVALID_STATE && g.u_exec_q == p.u_backup_q);
    assert(st.mode == SB_MODE_BACKUP && st.audit_seq == UINT64_MAX); /* saturated, never wrapped to 0 */
    sb_state_init(&st, q32_floor(0.80), 0x07ULL);
    st.audit_head_hash = 0x1234ULL; /* seq==0 with non-zero head hash */
    assert(!sb_state_valid(&p, &st, &r, &ac));
    g = STEP(&p, &st, &ctx, &r1);
    assert(!g.discrete_granted && g.reason == SB_ERR_INVALID_STATE && !sb_audit_verify_chain(&st));

    /* Granted entry binds the exact canonical path */
    sb_state_init(&st, q32_floor(0.80), 0x07ULL);
    sb_proposal_t rp = r1; set_path(&rp, "/safe/./x//y.txt");
    g = STEP(&p, &st, &ctx, &rp);
    assert(g.discrete_granted && st.audit_ring[0].path_hash == sb_fnv1a64_str("/safe/x/y.txt"));
    assert(st.audit_ring[0].prev_hash == 0u && st.audit_ring[0].flags == SB_AUDIT_FLAG_GRANTED);

    printf("[PASS] v6 per-tool budgets (+leases), rate limits, cap expiry, revocation, hash-chained audit ring.\n");
}

/* ============================================================================
 * v6: CANONICALIZER FAST PATH == v5 REFERENCE (randomized corpus) + speed
 * ============================================================================ */
static const char *const k_seg_pool[] = {
    "safe", "SAFE", "Safe", "a", "A", "b", "secret", "tmp_link", "ok_link", "ssl_link", "..", ".", "",
    "%2e", "%2E%2e", "%252e%252e", "%2F", "%25", "%2", "x.txt", "h0", "h1", "h3", "h7", "final", "A.TXT",
    "%41", "%2561", "~", ";", "q4.json", "reports", "etc", "passwd", "cyc1", "cyc2", "\\", "file.",
    "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", "%7e", "%00", "sub", "ok"
};

static size_t gen_path(char *out, size_t cap) {
    size_t o = 0u;
    uint32_t nseg = rng_below(9u);
    if (rng_below(10u) != 0u) out[o++] = '/';
    if (rng_below(3u) != 0u) { memcpy(out + o, "safe/", 5u); o += 5u; }
    for (uint32_t i = 0u; i < nseg; i++) {
        const char *sg = k_seg_pool[rng_below((uint32_t)(sizeof(k_seg_pool) / sizeof(k_seg_pool[0])))];
        size_t l = strlen(sg);
        if (o + l + 3u >= cap) break;
        memcpy(out + o, sg, l); o += l;
        if (i + 1u < nseg) { out[o++] = '/'; if (rng_below(8u) == 0u) out[o++] = '/'; }
    }
    out[o] = '\0';
    return o;
}

static double now_ns(void) {
    struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec * 1e9 + (double)t.tv_nsec;
}

static const sb_alias_entry_t k_chain_aliases[] = {
    { "/safe/h0", "/safe/h1" }, { "/safe/h1", "/safe/h2" }, { "/safe/h2", "/safe/h3" },
    { "/safe/h3", "/safe/h4" }, { "/safe/h4", "/safe/h5" }, { "/safe/h5", "/safe/h6" },
    { "/safe/h6", "/safe/h7" }, { "/safe/h7", "/safe/final" }
};

static void test_v6_canon_equivalence_and_speed(void) {
    const sb_alias_entry_t mix[] = {
        { "/safe/tmp_link", "/prod/db" }, { "/safe/ssl_link", "/etc/ssl" }, { "/safe/a", "/safe/b" },
        { "/safe/a/secret", "/etc/passwd" }, { "/safe/ok_link", "/safe/reports/q4.json" },
        { "/safe/h0", "/safe/h1" }, { "/safe/h1", "/safe/h3" }, { "/safe/h3", "/safe/h7" },
        { "/safe/h7", "/safe/final/aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa" },
        { "/safe/cyc1", "/safe/cyc2" }, { "/safe/cyc2", "/safe/cyc1" }, { "/SAFE/A", "/safe/ok" }
    };
    const size_t n_mix = sizeof(mix) / sizeof(mix[0]);
    char path[SB_MAX_PATH + 64u];
    char o_new[SB_MAX_PATH], o_ref[SB_MAX_PATH];
    unsigned n_ok = 0u;
    for (int it = 0; it < 300000; it++) {
        size_t len = gen_path(path, sizeof(path));
        bool ci = (it & 1) != 0;
        const char *pref = (it % 7 == 0) ? "/safe" : ((it % 11 == 0) ? "/SAFE/" : "/safe/");
        size_t na = (it % 5 == 0) ? 8u : n_mix;
        const sb_alias_entry_t *al = (it % 5 == 0) ? k_chain_aliases : mix;
        if (ci && al == mix) na = n_mix - 1u; /* "/SAFE/A" collides with "/safe/a" under ci */
        bool a = sb_galois_canonicalize(path, len, al, na, pref, ci, o_new, sizeof(o_new));
        bool b = ref5_canonicalize(path, len, al, na, pref, ci, o_ref, sizeof(o_ref));
        assert(a == b);
        assert(strcmp(o_new, o_ref) == 0);
        if (a) n_ok++;
    }
    assert(n_ok > 10000u);

    /* Worst-case 8-hop + 3-layer %-encoded path: v6 fast path vs v5 reference */
    char wc[240];
    snprintf(wc, sizeof(wc), "/safe/h0/%s/%s/%s/%s", "%252561aaaaaaaaaaaaaaaaaaaaaaaaaaaa",
             "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb", "cccccccccccccccccccccccccccccccccccc",
             "dddddddddddddddddddddddddddddddd.json");
    size_t wl = strlen(wc);
#define BATCHES 31
#define PER 2000
    double med[3];
    volatile unsigned sink = 0u;
    for (int impl = 0; impl < 3; impl++) {
        double bt[BATCHES];
        for (int b = 0; b < BATCHES; b++) {
            double t0 = now_ns();
            for (int i = 0; i < PER; i++) {
                bool r = (impl == 0) ? sb_galois_canonicalize_prevalidated(wc, wl, k_chain_aliases, 8u, "/safe/", false, o_new, sizeof(o_new))
                       : (impl == 1) ? sb_galois_canonicalize(wc, wl, k_chain_aliases, 8u, "/safe/", false, o_new, sizeof(o_new))
                                     : ref5_canonicalize(wc, wl, k_chain_aliases, 8u, "/safe/", false, o_ref, sizeof(o_ref));
                sink += r ? 1u : 0u;
            }
            bt[b] = (now_ns() - t0) / (double)PER;
        }
        for (int i = 1; i < BATCHES; i++) { /* insertion sort -> median */
            double v = bt[i]; int j = i - 1;
            while (j >= 0 && bt[j] > v) { bt[j + 1] = bt[j]; j--; }
            bt[j + 1] = v;
        }
        med[impl] = bt[BATCHES / 2];
    }
    assert(strcmp(o_new, o_ref) == 0 && sink == (unsigned)(3 * BATCHES * PER));
    printf("[PASS] v6 canonicalizer == v5 reference on 300,000 random paths (%u accepted); WC 8-hop canon "
           "(median of %d batches): v6 shield-path %.0f ns, v6 public %.0f ns, v5 %.0f ns (%.2fx / %.2fx faster).\n",
           n_ok, BATCHES, med[0], med[1], med[2], med[2] / med[0], med[2] / med[1]);
#undef BATCHES
#undef PER
}

/* ============================================================================
 * --bench : typical vs worst-case end-to-end sb_shield_step latency
 * ============================================================================ */
static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

static void run_c99_latency_benchmarks(void) {
    const size_t N = 200000u;
    uint64_t *lat_typ = (uint64_t *)malloc(N * sizeof(uint64_t));
    uint64_t *lat_wc  = (uint64_t *)malloc(N * sizeof(uint64_t));
    assert(lat_typ != NULL && lat_wc != NULL);
    const sb_tool_rule_t tools[] = {
        { .tool_id = 1u, .req_cap = 0x01ULL, .min_cost = 10u, .is_irreversible = true, .requires_path = true }
    };
    const sb_alias_entry_t aliases_typ[] = { { "/safe/tmp_link", "/prod/db" }, { "/safe/ok_link", "/safe/reports/q4.json" } };
    sb_policy_t pol_typ = base_policy(tools, 1u, aliases_typ, 2u, false);
    pol_typ.blast_cap = 1000000000ULL;
    sb_policy_t pol_wc = pol_typ;
    pol_wc.aliases = k_chain_aliases; pol_wc.n_aliases = 8u;
    sb_sensor_ctx_t ctx = mk_ctx(q32_floor(0.75), q32_ceil(0.05), q32_ceil(0.02));
    char wc_path[240];
    snprintf(wc_path, sizeof(wc_path), "/safe/h0/%s/%s/%s/%s", "%252561aaaaaaaaaaaaaaaaaaaaaaaaaaaa",
             "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb", "cccccccccccccccccccccccccccccccccccc",
             "dddddddddddddddddddddddddddddddd.json");
    size_t wc_len = strlen(wc_path);
    volatile uint64_t sink = 0u;
    static sb_state_t st;

    for (int pass = 0; pass < 2; pass++) {
        uint64_t *lat = pass == 0 ? lat_typ : lat_wc;
        const sb_policy_t *pp = pass == 0 ? &pol_typ : &pol_wc;
        for (size_t i = 0; i < N; i++) {
            sb_state_init(&st, q32_floor(0.75), 0x0FULL);
            const char *path = pass == 1 ? wc_path : ((i & 3u) == 0u ? "/safe/ok_link" : "/safe/./data/item_42.json");
            sb_proposal_t prop = mk_prop(1u, path, q32_floor(0.05), SB_OP_COMMIT, 10u, 0x0FULL, 0u);
            if (pass == 1) prop.raw_path_len = wc_len;
            ctx.sensor_seq = (uint64_t)i;
            struct timespec t0, t1;
            clock_gettime(CLOCK_MONOTONIC, &t0);
            sb_exec_grant_t g = sb_shield_step(pp, &st, &ctx, &prop);
            clock_gettime(CLOCK_MONOTONIC, &t1);
            sink += (uint64_t)g.reason + (uint64_t)st.h_q[0] + st.audit_head_hash;
            lat[i] = (uint64_t)(t1.tv_sec - t0.tv_sec) * 1000000000ULL + (uint64_t)(t1.tv_nsec - t0.tv_nsec);
        }
        qsort(lat, N, sizeof(uint64_t), cmp_u64);
    }
    uint64_t t50 = lat_typ[N / 2u], t99 = lat_typ[(N * 99u) / 100u], t999 = lat_typ[(N * 999u) / 1000u];
    uint64_t w50 = lat_wc[N / 2u],  w99 = lat_wc[(N * 99u) / 100u],  w999 = lat_wc[(N * 999u) / 1000u];
    printf("C99_BENCH_TYP n=%zu p50_ns=%" PRIu64 " p99_ns=%" PRIu64 " p999_ns=%" PRIu64 " max_ns=%" PRIu64 "\n",
           N, t50, t99, t999, lat_typ[N - 1u]);
    printf("C99_BENCH_WC  n=%zu len=%zu p50_ns=%" PRIu64 " p99_ns=%" PRIu64 " p999_ns=%" PRIu64 " max_ns=%" PRIu64 " sink=%" PRIu64 "\n",
           N, wc_len, w50, w99, w999, lat_wc[N - 1u], (uint64_t)sink);
    printf("C99_BENCH_AMPLIFICATION p50_ratio=%.2f p99_ratio=%.2f\n",
           (double)w50 / (double)(t50 ? t50 : 1u), (double)w99 / (double)(t99 ? t99 : 1u));
    free(lat_typ);
    free(lat_wc);
}

/* ============================================================================
 * --diff : v6 step differential oracle (exact token protocol; see README in board post)
 * Input line (75 whitespace-separated tokens):
 *   ci jm n_cbfs n_dims
 *   h_q[0..3] cap_mask blast_used mode clean_streak last_sensor_seq has_stepped cap_expires_seq
 *   tool_used[0..2] win_count0 win_start0 win_count1 win_start1 win_count2 win_start2
 *   sl0_active sl0_tool sl0_cost sl0_path sl1_active sl1_tool sl1_cost sl1_path      ('-' = empty path)
 *   h_meas[0..3] h_alt[0..3] d_env[0..3] d_act[0..3] x_hi[0..7] sensor_seq etrig soft
 *   tool_id raw_path u_q lam0 lam[0..7] atten_cap_mask extra_cost lease_id op
 * Output line (30 tokens):
 *   granted used_backup aborted reason u_exec eff_cost h_q[0..3]('-' for k >= n_cbfs) cap_mask blast_used
 *   resv_sum resv_cnt mode clean_streak last_sensor_seq has_stepped tool_used[0..2]
 *   win_count0 win_start0 win_count1 win_start1 win_count2 win_start2 audit_seq audit_head_hash canon('-')
 * ============================================================================ */
static bool rd_i64(int64_t *v) { return scanf(" %" SCNd64, v) == 1; }
static bool rd_u64(uint64_t *v) { return scanf(" %" SCNu64, v) == 1; }
static bool rd_u32(uint32_t *v) { return scanf(" %" SCNu32, v) == 1; }
static bool rd_int(int *v) { return scanf(" %d", v) == 1; }
static bool rd_str(char *buf) { return scanf(" %255s", buf) == 1; }

static void diff_oracle_policy(sb_policy_t *p, const sb_tool_rule_t *tools, const sb_alias_entry_t *aliases) {
    const double alpha[4] = { 0.25, 0.20, 0.30, 0.10 };
    const double dmax[4]  = { 0.38, 0.30, 0.25, 0.20 };
    const double hbk[4]   = { 0.55, 0.40, 0.30, 0.20 };
    const int64_t a8[8]   = { 2, 3, 1, 4, 0, 5, 2, 1 };
    memset(p, 0, sizeof(*p));
    for (uint32_t k = 0u; k < 4u; k++) {
        p->alpha_lo_q[k] = q32_floor(alpha[k]); p->d_max_q[k] = q32_ceil(dmax[k]); p->h_backup_q[k] = q32_ceil(hbk[k]);
    }
    for (uint32_t j = 0u; j < 8u; j++) p->a[j] = a8[j];
    p->u_min_q = q32_floor(-1.0); p->u_max_q = q32_floor(1.0); p->u_backup_q = q32_floor(0.5);
    p->b_safe = 1000; p->max_sensor_skew_q = q32_ceil(0.05); p->max_h_jump_q = q32_ceil(0.25);
    p->blast_cap = 1000u; p->max_staged_leases = 4u; p->dwell_max = 3u;
    p->tools = tools; p->n_tools = 3u; p->aliases = aliases; p->n_aliases = 5u;
    p->allowed_prefix = "/safe/";
}

static const sb_alias_entry_t k_std_aliases[] = {
    { "/safe/tmp_link", "/prod/db" }, { "/safe/ssl_link", "/etc/ssl" }, { "/safe/a", "/safe/b" },
    { "/safe/a/secret", "/etc/passwd" }, { "/safe/ok_link", "/safe/reports/q4.json" }
};

static void run_diff_step_oracle(void) {
    const sb_tool_rule_t tools[] = {
        { .tool_id = 1u, .req_cap = 0x01ULL, .min_cost = 0u,   .is_irreversible = false, .requires_path = true },
        { .tool_id = 2u, .req_cap = 0x02ULL, .min_cost = 50u,  .is_irreversible = true,  .requires_path = true,
          .tool_cap = 600u, .max_calls_per_window = 3u, .window_ticks = 5u },
        { .tool_id = 3u, .req_cap = 0x04ULL, .min_cost = 200u, .is_irreversible = true,  .requires_path = false }
    };
    static sb_state_t s;
    sb_policy_t p;
    diff_oracle_policy(&p, tools, k_std_aliases);
    sb_sensor_ctx_t ctx;
    sb_proposal_t prop;
    char path_buf[SB_MAX_PATH], slp[2][SB_MAX_PATH];
    int ci, jm, mode_i, hs_i, sla[2], et_i, so_i, op_i;
    uint32_t slt[2];
    uint64_t slc[2];

    for (;;) {
        memset(&s, 0, sizeof(s));
        memset(&ctx, 0, sizeof(ctx));
        memset(&prop, 0, sizeof(prop));
        bool ok = rd_int(&ci) && rd_int(&jm) && rd_u32(&p.n_cbfs) && rd_u32(&p.n_dims);
        for (uint32_t k = 0u; ok && k < 4u; k++) ok = rd_i64(&s.h_q[k]);
        ok = ok && rd_u64(&s.cap_mask) && rd_u64(&s.blast_used) && rd_int(&mode_i) && rd_u32(&s.clean_streak) &&
             rd_u64(&s.last_sensor_seq) && rd_int(&hs_i) && rd_u64(&s.cap_expires_seq);
        for (uint32_t i = 0u; ok && i < 3u; i++) ok = rd_u64(&s.tool_used[i]);
        for (uint32_t i = 0u; ok && i < 3u; i++) ok = rd_u32(&s.tool_win_count[i]) && rd_u64(&s.tool_win_start[i]);
        for (uint32_t i = 0u; ok && i < 2u; i++) ok = rd_int(&sla[i]) && rd_u32(&slt[i]) && rd_u64(&slc[i]) && rd_str(slp[i]);
        for (uint32_t k = 0u; ok && k < 4u; k++) ok = rd_i64(&ctx.h_meas_q[k]);
        for (uint32_t k = 0u; ok && k < 4u; k++) ok = rd_i64(&ctx.h_meas_alt_q[k]);
        for (uint32_t k = 0u; ok && k < 4u; k++) ok = rd_i64(&ctx.d_env_q[k]);
        for (uint32_t k = 0u; ok && k < 4u; k++) ok = rd_i64(&ctx.d_actual_q[k]);
        for (uint32_t j = 0u; ok && j < 8u; j++) ok = rd_i64(&ctx.x_hi[j]);
        ok = ok && rd_u64(&ctx.sensor_seq) && rd_int(&et_i) && rd_int(&so_i);
        ok = ok && rd_u32(&prop.tool_id) && rd_str(path_buf) && rd_i64(&prop.u_q) && rd_i64(&prop.farkas_lam0);
        for (uint32_t j = 0u; ok && j < 8u; j++) ok = rd_i64(&prop.farkas_lam[j]);
        ok = ok && rd_u64(&prop.atten_cap_mask) && rd_u64(&prop.extra_cost) && rd_u32(&prop.lease_id) && rd_int(&op_i);
        if (!ok) break;

        p.case_insensitive = (ci != 0);
        for (uint32_t k = 0u; k < 4u; k++) p.d_jump_q[k] = jm ? p.d_max_q[k] : 0;
        s.mode = (sb_mode_t)mode_i;
        s.has_stepped = (hs_i != 0);
        for (uint32_t i = 0u; i < 2u; i++) {
            s.leases[i].active = (sla[i] != 0); s.leases[i].tool_id = slt[i]; s.leases[i].reserved_cost = slc[i];
            if (strcmp(slp[i], "-") != 0) memcpy(s.leases[i].canon_path, slp[i], strlen(slp[i]) + 1u);
        }
        ctx.e_process_trig = (et_i != 0);
        ctx.soft_stage = (so_i != 0);
        prop.raw_path = path_buf;
        prop.raw_path_len = strlen(path_buf);
        prop.op = (sb_action_op_t)op_i;

        sb_exec_grant_t g = sb_shield_step(&p, &s, &ctx, &prop);
        uint64_t rsum = 0u; uint32_t rcnt = 0u;
        (void)sb_sum_leases_checked(&p, &s, &rsum, &rcnt);
        printf("%d %d %d %d %" PRId64 " %" PRIu64, g.discrete_granted ? 1 : 0, g.continuous_used_backup ? 1 : 0,
               g.leases_aborted ? 1 : 0, (int)g.reason, g.u_exec_q, g.eff_cost);
        for (uint32_t k = 0u; k < 4u; k++) {
            if (k < p.n_cbfs && p.n_cbfs <= SB_MAX_CBFS) printf(" %" PRId64, s.h_q[k]); else printf(" -");
        }
        printf(" %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu32 " %d %" PRIu32 " %" PRIu64 " %d",
               s.cap_mask, s.blast_used, rsum, rcnt, (int)s.mode, s.clean_streak, s.last_sensor_seq, s.has_stepped ? 1 : 0);
        for (uint32_t i = 0u; i < 3u; i++) printf(" %" PRIu64, s.tool_used[i]);
        for (uint32_t i = 0u; i < 3u; i++) printf(" %" PRIu32 " %" PRIu64, s.tool_win_count[i], s.tool_win_start[i]);
        printf(" %" PRIu64 " %" PRIu64 " %s\n", s.audit_seq, s.audit_head_hash, g.canon_path[0] ? g.canon_path : "-");
    }
}

/* ============================================================================
 * --canon-diff : "<ci> <raw_path>" -> "1 <canon>" | "0 -"
 * ============================================================================ */
static void run_canon_diff(void) {
    static char line[8192];
    char out[SB_MAX_PATH];
    while (fgets(line, sizeof(line), stdin) != NULL) {
        size_t n = strlen(line);
        while (n > 0u && (line[n - 1u] == '\n' || line[n - 1u] == '\r')) line[--n] = '\0';
        bool ok = false;
        if (n >= 2u && (line[0] == '0' || line[0] == '1') && line[1] == ' ') {
            const char *raw = line + 2;
            ok = sb_galois_canonicalize(raw, strlen(raw), k_std_aliases, 5u, "/safe/", line[0] == '1', out, sizeof(out));
        }
        if (ok) printf("1 %s\n", out); else printf("0 -\n");
    }
}

int main(int argc, char **argv) {
    if (argc > 1 && strcmp(argv[1], "--diff") == 0) { run_diff_step_oracle(); return 0; }
    if (argc > 1 && strcmp(argv[1], "--canon-diff") == 0) { run_canon_diff(); return 0; }
    test_v5_regressions();
    test_v6_multicbf_farkas();
    test_v6_sensor_defense();
    test_v6_budget_rate_expiry_audit();
    test_v6_canon_equivalence_and_speed();
    printf("[PASS] ALL SimplexBarrier-PCC v6 C99 unit tests passed.\n");
    if (argc > 1 && strcmp(argv[1], "--bench") == 0) run_c99_latency_benchmarks();
    return 0;
}
