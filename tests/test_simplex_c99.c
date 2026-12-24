/*
 * SimplexBarrier-PCC v4 — Strict ISO C99 Unit Suite, Differential Oracle & Latency Benchmark
 * ==========================================================================================
 * Covers ALL Round-1, Round-2 AND Independent Cleanroom Audit (v4) regressions:
 *   - Claude PoC #1: Unbounded `u_q = 2^60` actuator inflation & sensor-anchored `h_meas_q`
 *   - Claude PoC #2: Fail-safe backup (`u_exec_q = u_backup_q`, `mode = BACKUP`, leases aborted)
 *                    on `d_actual_q > d_env_q`, `h_meas_q < 0`, `s->h_q < 0`, or corrupt `mode`
 *   - Claude PoC #3: Lease-swap TOCTOU (`/safe/a.txt` -> `/safe/other.db` or cost mismatch)
 *   - POSIX case-preservation when `case_insensitive = false`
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

static void test_unit_and_regressions(void) {
    const sb_tool_rule_t tools[] = {
        { .tool_id = 1u, .req_cap = 0x01ULL, .min_cost = 0u,   .is_irreversible = false, .requires_path = true  },
        { .tool_id = 2u, .req_cap = 0x02ULL, .min_cost = 50u,  .is_irreversible = true,  .requires_path = true  },
        { .tool_id = 3u, .req_cap = 0x04ULL, .min_cost = 200u, .is_irreversible = true,  .requires_path = false }
    };
    const sb_alias_entry_t aliases[] = {
        { "/safe/tmp_link", "/prod/db" },
        { "/safe/ssl_link", "/etc/ssl" },
        { "/safe/hop1",     "/safe/hop2" },
        { "/safe/hop2",     "/etc/passwd" },
        { "/safe/cyc_a",    "/safe/cyc_b" },
        { "/safe/cyc_b",    "/safe/cyc_a" },
        { "/safe/a",        "/safe/b" },
        { "/safe/a/secret", "/etc/passwd" },
        { "/safe/ok_link",  "/safe/reports/q4.json" }
    };
    const size_t n_aliases = sizeof(aliases) / sizeof(aliases[0]);

    sb_policy_t pol = {
        .alpha_lo_q        = q32_floor(0.25),
        .d_max_q           = q32_ceil(0.38),
        .u_min_q           = q32_floor(-1.00),
        .u_max_q           = q32_floor(1.00),
        .u_backup_q        = q32_floor(0.50),
        .h_backup_q        = q32_ceil(0.55),
        .a1                = 2,
        .a2                = 3,
        .b_safe            = 1000,
        .blast_cap         = 1000u,
        .max_staged_leases = 4u,
        .dwell_max         = 3u,
        .tools             = tools,
        .n_tools           = 3u,
        .aliases           = aliases,
        .n_aliases         = n_aliases,
        .allowed_prefix    = "/safe/",
        .case_insensitive  = true
    };
    assert(sb_policy_valid(&pol));

    /* Policy validation: actuator bounds, `..` in alias target, duplicate folded alias, zero min_cost */
    sb_policy_t bad_pol = pol;
    bad_pol.u_max_q = q32_floor(0.40); /* < u_backup_q */
    assert(!sb_policy_valid(&bad_pol));
    bad_pol = pol; bad_pol.u_min_q = q32_floor(0.60); /* > u_backup_q */
    assert(!sb_policy_valid(&bad_pol));

    const sb_alias_entry_t dotdot_alias[] = { { "/safe/l1", "/safe/l2/../ok" } };
    bad_pol = pol; bad_pol.aliases = dotdot_alias; bad_pol.n_aliases = 1u;
    assert(!sb_policy_valid(&bad_pol));

    const sb_alias_entry_t dup_ci_alias[] = { { "/safe/a", "/safe/b" }, { "/safe/A", "/vault" } };
    bad_pol = pol; bad_pol.aliases = dup_ci_alias; bad_pol.n_aliases = 2u;
    assert(!sb_policy_valid(&bad_pol));

    const sb_tool_rule_t zero_irrev[] = { { .tool_id = 2u, .req_cap = 1u, .min_cost = 0u, .is_irreversible = true, .requires_path = false } };
    bad_pol = pol; bad_pol.tools = zero_irrev; bad_pol.n_tools = 1u;
    assert(!sb_policy_valid(&bad_pol));

    const sb_tool_rule_t dup_tool[] = {
        { .tool_id = 1u, .req_cap = 1u, .min_cost = 1u, .is_irreversible = true, .requires_path = false },
        { .tool_id = 1u, .req_cap = 2u, .min_cost = 1u, .is_irreversible = true, .requires_path = false }
    };
    bad_pol = pol; bad_pol.tools = dup_tool; bad_pol.n_tools = 2u;
    assert(!sb_policy_valid(&bad_pol));

    bad_pol = pol; bad_pol.dwell_max = 0u;
    assert(!sb_policy_valid(&bad_pol));

    /* Hardened Galois Canonicalizer (33 attacks + case preservation on POSIX) */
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
        assert(!sb_galois_canonicalize(bad_paths[i], strlen(bad_paths[i]),
                                       aliases, n_aliases, "/safe/", true, canon, sizeof(canon)));
        assert(canon[0] == '\0');
    }
    assert(!sb_galois_canonicalize("/safe/tmp_link", 14u, NULL, 5u, "/safe/", true, canon, sizeof(canon)));
    assert(sb_galois_canonicalize("/safe/ok_link", 13u, aliases, n_aliases, "/safe/", true, canon, sizeof(canon)));
    assert(strcmp(canon, "/safe/reports/q4.json") == 0);
    /* Original case preserved even when `case_insensitive = true` (POSIX-safe!) */
    assert(sb_galois_canonicalize("/safe/Report_Q4.JSON", 20u, aliases, n_aliases, "/safe/", true, canon, sizeof(canon)));
    assert(strcmp(canon, "/safe/Report_Q4.JSON") == 0);
    assert(sb_galois_canonicalize("/safe/Report_Q4.JSON", 20u, aliases, n_aliases, "/safe/", false, canon, sizeof(canon)));
    assert(strcmp(canon, "/safe/Report_Q4.JSON") == 0);

    /* ========================================================================
     * CLAUDE PoC #1 REGRESSION: Unbounded u_q = 2^60 inflation & h_meas_q anchor
     * ======================================================================== */
    sb_state_t st;
    sb_state_init(&st, q32_floor(0.80), 0x03ULL);
    sb_sensor_ctx_t ctx = {
        .h_meas_q = q32_floor(0.80),
        .d_env_q = q32_ceil(0.05), .d_actual_q = q32_ceil(0.02),
        .x1_hi = 100, .x2_hi = 100, .e_process_trig = false, .soft_stage = false
    };
    sb_proposal_t p_inflate = {
        .tool_id = 1u, .raw_path = "/safe/ok.txt", .raw_path_len = 12u,
        .u_q = SB_DOMAIN_LIMIT_Q32, /* 2^60 attack! */
        .farkas_lam0 = 1, .farkas_lam1 = 2, .farkas_lam2 = 3,
        .atten_cap_mask = 0x03ULL, .extra_cost = 0u, .lease_id = 0u, .op = SB_OP_COMMIT
    };
    sb_exec_grant_t g_inf = sb_shield_step(&pol, &st, &ctx, &p_inflate);
    assert(!g_inf.discrete_granted && g_inf.continuous_used_backup);
    assert(g_inf.reason == SB_ERR_DOMAIN && g_inf.u_exec_q == pol.u_backup_q);
    assert(st.mode == SB_MODE_BACKUP);

    /* Even if internal st.h_q were stale/high, trusted ctx.h_meas_q = 0.0 anchors the CBF check! */
    sb_state_init(&st, q32_floor(100.0), 0x03ULL);
    sb_sensor_ctx_t ctx_low = ctx; ctx_low.h_meas_q = 0;
    sb_proposal_t p_neg_u = p_inflate; p_neg_u.u_q = q32_floor(-0.01);
    sb_exec_grant_t g_anch = sb_shield_step(&pol, &st, &ctx_low, &p_neg_u);
    assert(!g_anch.discrete_granted && g_anch.continuous_used_backup && g_anch.reason == SB_ERR_CBF);

    /* ========================================================================
     * CLAUDE PoC #2 REGRESSION: Fail-safe backup on d_actual > d_env or h < 0
     * ======================================================================== */
    sb_state_init(&st, q32_floor(0.80), 0x03ULL);
    sb_proposal_t p_stage = {
        .tool_id = 2u, .raw_path = "/safe/a.txt", .raw_path_len = 11u,
        .u_q = 0, .farkas_lam0 = 1, .farkas_lam1 = 2, .farkas_lam2 = 3,
        .atten_cap_mask = 0x03ULL, .extra_cost = 500u, .lease_id = 0u, .op = SB_OP_STAGE_LEASE
    };
    assert(sb_shield_step(&pol, &st, &ctx, &p_stage).discrete_granted);
    assert(st.leases[0].active);

    /* Inject d_actual_q > d_env_q: MUST enter BACKUP, abort leases, output u_backup_q (NEVER 0!) */
    sb_sensor_ctx_t ctx_oob = ctx;
    ctx_oob.d_env_q = q32_ceil(0.10);
    ctx_oob.d_actual_q = q32_ceil(0.35);
    sb_proposal_t p_ok_read = p_stage; p_ok_read.tool_id = 1u; p_ok_read.op = SB_OP_COMMIT;
    sb_exec_grant_t g_oob = sb_shield_step(&pol, &st, &ctx_oob, &p_ok_read);
    assert(!g_oob.discrete_granted && g_oob.continuous_used_backup);
    assert(g_oob.reason == SB_ERR_INVALID_SENSOR && g_oob.u_exec_q == pol.u_backup_q);
    assert(g_oob.leases_aborted && !st.leases[0].active);
    assert(st.mode == SB_MODE_BACKUP && st.clean_streak == 0u);

    /* Inject negative st.h_q < 0: MUST enter BACKUP and output u_backup_q (NEVER 0!) */
    sb_state_init(&st, -100, 0x03ULL);
    sb_exec_grant_t g_negh = sb_shield_step(&pol, &st, &ctx, &p_ok_read);
    assert(!g_negh.discrete_granted && g_negh.continuous_used_backup);
    assert(g_negh.reason == SB_ERR_INVALID_STATE && g_negh.u_exec_q == pol.u_backup_q);
    assert(st.mode == SB_MODE_BACKUP && st.h_q >= 0);

    /* Inject negative ctx.h_meas_q < 0: MUST enter BACKUP and output u_backup_q */
    sb_state_init(&st, q32_floor(0.80), 0x03ULL);
    sb_sensor_ctx_t ctx_neg_h = ctx; ctx_neg_h.h_meas_q = -50;
    sb_exec_grant_t g_negm = sb_shield_step(&pol, &st, &ctx_neg_h, &p_ok_read);
    assert(!g_negm.discrete_granted && g_negm.continuous_used_backup);
    assert(g_negm.reason == SB_ERR_INVALID_SENSOR && g_negm.u_exec_q == pol.u_backup_q);
    assert(st.mode == SB_MODE_BACKUP && st.h_q == 0);

    /* ========================================================================
     * CLAUDE PoC #3 REGRESSION: Lease-swap TOCTOU (path & cost binding!)
     * ======================================================================== */
    sb_state_init(&st, q32_floor(0.80), 0x03ULL);
    p_stage.extra_cost = 1000u;
    sb_exec_grant_t g1 = sb_shield_step(&pol, &st, &ctx, &p_stage);
    assert(g1.discrete_granted && g1.lease_id == 0u && g1.eff_cost == 1000u);
    assert(st.leases[0].active && strcmp(st.leases[0].canon_path, "/safe/a.txt") == 0);

    /* 3a. Path swap `/safe/a.txt` -> `/safe/other.db` MUST FAIL! */
    sb_proposal_t p_swap_path = p_stage;
    p_swap_path.raw_path = "/safe/other.db"; p_swap_path.raw_path_len = 14u;
    p_swap_path.op = SB_OP_COMMIT_LEASE;
    sb_exec_grant_t gsp = sb_shield_step(&pol, &st, &ctx, &p_swap_path);
    assert(!gsp.discrete_granted && gsp.reason == SB_ERR_LEASE_STATE && st.leases[0].active);

    /* 3b. Cost mismatch `extra_cost = 50 != 1000` on COMMIT_LEASE & ABORT_LEASE MUST FAIL! */
    sb_proposal_t p_swap_cost = p_stage;
    p_swap_cost.extra_cost = 50u; p_swap_cost.op = SB_OP_COMMIT_LEASE;
    assert(sb_shield_step(&pol, &st, &ctx, &p_swap_cost).reason == SB_ERR_LEASE_STATE);
    p_swap_cost.op = SB_OP_ABORT_LEASE;
    assert(sb_shield_step(&pol, &st, &ctx, &p_swap_cost).reason == SB_ERR_LEASE_STATE);
    assert(st.leases[0].active);

    /* 3c. Cross-tool abort MUST FAIL! */
    sb_proposal_t p_xtool = p_stage; p_xtool.tool_id = 1u; p_xtool.op = SB_OP_ABORT_LEASE;
    assert(sb_shield_step(&pol, &st, &ctx, &p_xtool).reason == SB_ERR_LEASE_STATE);

    /* 3d. Exact match (tool=2, path="/safe/a.txt", cost=1000) ABORT restores 100% budget! */
    sb_proposal_t p_ab = p_stage; p_ab.op = SB_OP_ABORT_LEASE;
    sb_exec_grant_t gab = sb_shield_step(&pol, &st, &ctx, &p_ab);
    assert(gab.discrete_granted && gab.eff_cost == 1000u && !st.leases[0].active);
    sb_proposal_t p_comm = p_stage; p_comm.op = SB_OP_COMMIT;
    sb_exec_grant_t gfull = sb_shield_step(&pol, &st, &ctx, &p_comm);
    assert(gfull.discrete_granted && gfull.eff_cost == 1000u && st.blast_used == 1000u);

    /* 4. STAGE_LEASE + narrowing blocked; valid narrowing aborts active lease with leases_aborted=true */
    sb_state_init(&st, q32_floor(0.80), 0x03ULL);
    sb_proposal_t p_sn = p_stage; p_sn.atten_cap_mask = 0x02ULL;
    assert(sb_shield_step(&pol, &st, &ctx, &p_sn).reason == SB_ERR_LEASE_STATE);
    assert(sb_shield_step(&pol, &st, &ctx, &p_stage).discrete_granted && st.leases[0].active);
    sb_proposal_t p_read_nar = p_stage; p_read_nar.tool_id = 1u; p_read_nar.op = SB_OP_COMMIT; p_read_nar.atten_cap_mask = 0x01ULL;
    sb_exec_grant_t gnar = sb_shield_step(&pol, &st, &ctx, &p_read_nar);
    assert(gnar.discrete_granted && gnar.leases_aborted && !st.leases[0].active && st.blast_used == 0u);

    /* 5. Real `is_irreversible` semantics in LEASE_STAGED */
    sb_state_init(&st, q32_floor(0.80), 0x03ULL);
    st.mode = SB_MODE_LEASE_STAGED;
    sb_proposal_t p_read = p_stage; p_read.tool_id = 1u; p_read.op = SB_OP_COMMIT;
    sb_exec_grant_t grd = sb_shield_step(&pol, &st, &ctx, &p_read);
    assert(grd.discrete_granted && grd.eff_cost == 0u && st.blast_used == 0u);
    st.mode = SB_MODE_LEASE_STAGED;
    assert(sb_shield_step(&pol, &st, &ctx, &p_comm).reason == SB_ERR_LEASE_STAGE);

    /* 6. Overflow freedom near 2^60 + INT64_MIN sensor fail-safe + corrupt mode=99 fail-safe */
    sb_policy_t pol_max = pol;
    pol_max.u_backup_q = SB_DOMAIN_LIMIT_Q32; pol_max.u_max_q = SB_DOMAIN_LIMIT_Q32; pol_max.d_max_q = 0;
    sb_state_init(&st, SB_DOMAIN_LIMIT_Q32 - 5, 0x03ULL);
    st.mode = SB_MODE_BACKUP;
    sb_sensor_ctx_t ctx_ovf = { .h_meas_q = SB_DOMAIN_LIMIT_Q32 - 5, .d_env_q = 0, .d_actual_q = 0,
                                .x1_hi = 100, .x2_hi = 100, .e_process_trig = true, .soft_stage = false };
    for (int k = 0; k < 40; k++) {
        ctx_ovf.h_meas_q = st.h_q;
        (void)sb_shield_step(&pol_max, &st, &ctx_ovf, &p_read);
        assert(st.h_q >= 0 && st.h_q <= SB_DOMAIN_LIMIT_Q32);
    }
    ctx_ovf.d_actual_q = INT64_MIN;
    sb_exec_grant_t g_imin = sb_shield_step(&pol, &st, &ctx_ovf, &p_read);
    assert(g_imin.reason == SB_ERR_INVALID_SENSOR && g_imin.u_exec_q == pol.u_backup_q && st.mode == SB_MODE_BACKUP);

    st.mode = (sb_mode_t)99;
    sb_exec_grant_t g_cm = sb_shield_step(&pol, &st, &ctx, &p_read);
    assert(g_cm.reason == SB_ERR_INVALID_STATE && g_cm.u_exec_q == pol.u_backup_q && st.mode == SB_MODE_BACKUP);

    printf("[PASS] All v4 C99 invariants, 33 Galois attacks, 3 Claude PoC regressions (u_q=2^60, d_actual>d_env/h<0 fail-safe, lease-swap TOCTOU) & overflow checks passed.\n");
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a;
    uint64_t y = *(const uint64_t *)b;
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
    const sb_alias_entry_t aliases_typ[] = {
        { "/safe/tmp_link", "/prod/db" },
        { "/safe/ok_link",  "/safe/reports/q4.json" }
    };
    const sb_alias_entry_t aliases_wc[] = {
        { "/safe/h0", "/safe/h1" }, { "/safe/h1", "/safe/h2" },
        { "/safe/h2", "/safe/h3" }, { "/safe/h3", "/safe/h4" },
        { "/safe/h4", "/safe/h5" }, { "/safe/h5", "/safe/h6" },
        { "/safe/h6", "/safe/h7" }, { "/safe/h7", "/safe/final" }
    };

    sb_policy_t pol_typ = {
        .alpha_lo_q = q32_floor(0.25), .d_max_q = q32_ceil(0.38),
        .u_min_q = q32_floor(-1.00), .u_max_q = q32_floor(1.00),
        .u_backup_q = q32_floor(0.50), .h_backup_q = q32_ceil(0.55),
        .a1 = 2, .a2 = 3, .b_safe = 1000,
        .blast_cap = 1000000000ULL, .max_staged_leases = 4u, .dwell_max = 3u,
        .tools = tools, .n_tools = 1u, .aliases = aliases_typ, .n_aliases = 2u,
        .allowed_prefix = "/safe/", .case_insensitive = true
    };
    sb_policy_t pol_wc = pol_typ;
    pol_wc.aliases = aliases_wc; pol_wc.n_aliases = 8u;

    sb_sensor_ctx_t ctx = {
        .h_meas_q = q32_floor(0.75),
        .d_env_q = q32_ceil(0.05), .d_actual_q = q32_ceil(0.02),
        .x1_hi = 100, .x2_hi = 100, .e_process_trig = false, .soft_stage = false
    };

    char wc_path[240];
    snprintf(wc_path, sizeof(wc_path),
             "/safe/h0/%s/%s/%s/%s",
             "%252561aaaaaaaaaaaaaaaaaaaaaaaaaaaa",
             "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
             "cccccccccccccccccccccccccccccccccccc",
             "dddddddddddddddddddddddddddddddd.json");
    size_t wc_len = strlen(wc_path);
    volatile uint64_t sink = 0u;

    for (size_t i = 0; i < N; i++) {
        sb_state_t st; sb_state_init(&st, q32_floor(0.75), 0x0FULL);
        const char *path = (i & 3u) == 0u ? "/safe/ok_link" : "/safe/./data/item_42.json";
        sb_proposal_t prop = {
            .tool_id = 1u, .raw_path = path, .raw_path_len = strlen(path),
            .u_q = q32_floor(0.05), .farkas_lam0 = 1, .farkas_lam1 = 2, .farkas_lam2 = 3,
            .atten_cap_mask = 0x0FULL, .extra_cost = 10u, .lease_id = 0u, .op = SB_OP_COMMIT
        };
        struct timespec t0, t1;
        clock_gettime(CLOCK_MONOTONIC, &t0);
        sb_exec_grant_t g = sb_shield_step(&pol_typ, &st, &ctx, &prop);
        clock_gettime(CLOCK_MONOTONIC, &t1);
        sink += (uint64_t)g.reason + (uint64_t)st.h_q;
        lat_typ[i] = (uint64_t)(t1.tv_sec - t0.tv_sec) * 1000000000ULL + (uint64_t)(t1.tv_nsec - t0.tv_nsec);
    }

    for (size_t i = 0; i < N; i++) {
        sb_state_t st; sb_state_init(&st, q32_floor(0.75), 0x0FULL);
        sb_proposal_t prop = {
            .tool_id = 1u, .raw_path = wc_path, .raw_path_len = wc_len,
            .u_q = q32_floor(0.05), .farkas_lam0 = 1, .farkas_lam1 = 2, .farkas_lam2 = 3,
            .atten_cap_mask = 0x0FULL, .extra_cost = 10u, .lease_id = 0u, .op = SB_OP_COMMIT
        };
        struct timespec t0, t1;
        clock_gettime(CLOCK_MONOTONIC, &t0);
        sb_exec_grant_t g = sb_shield_step(&pol_wc, &st, &ctx, &prop);
        clock_gettime(CLOCK_MONOTONIC, &t1);
        sink += (uint64_t)g.reason + (uint64_t)st.h_q;
        lat_wc[i] = (uint64_t)(t1.tv_sec - t0.tv_sec) * 1000000000ULL + (uint64_t)(t1.tv_nsec - t0.tv_nsec);
    }

    qsort(lat_typ, N, sizeof(uint64_t), cmp_u64);
    qsort(lat_wc,  N, sizeof(uint64_t), cmp_u64);
    printf("C99_BENCH_TYP n=%zu p50_ns=%" PRIu64 " p99_ns=%" PRIu64 " p999_ns=%" PRIu64 " max_ns=%" PRIu64 "\n",
           N, lat_typ[(size_t)(0.50 * (double)N)], lat_typ[(size_t)(0.99 * (double)N)],
           lat_typ[(size_t)(0.999 * (double)N)], lat_typ[N - 1u]);
    printf("C99_BENCH_WC  n=%zu len=%zu p50_ns=%" PRIu64 " p99_ns=%" PRIu64 " p999_ns=%" PRIu64 " max_ns=%" PRIu64 " sink=%" PRIu64 "\n",
           N, wc_len, lat_wc[(size_t)(0.50 * (double)N)], lat_wc[(size_t)(0.99 * (double)N)],
           lat_wc[(size_t)(0.999 * (double)N)], lat_wc[N - 1u], (uint64_t)sink);

    free(lat_typ);
    free(lat_wc);
}

static void run_diff_step_oracle(void) {
    const sb_tool_rule_t tools[] = {
        { .tool_id = 1u, .req_cap = 0x01ULL, .min_cost = 0u,  .is_irreversible = false, .requires_path = true },
        { .tool_id = 2u, .req_cap = 0x02ULL, .min_cost = 50u, .is_irreversible = true,  .requires_path = true }
    };
    const sb_alias_entry_t aliases[] = {
        { "/safe/tmp_link", "/prod/db" },
        { "/safe/ssl_link", "/etc/ssl" },
        { "/safe/a",        "/safe/b" },
        { "/safe/a/secret", "/etc/passwd" },
        { "/safe/ok_link",  "/safe/reports/q4.json" }
    };

    sb_policy_t p = {
        .alpha_lo_q = q32_floor(0.25), .d_max_q = q32_ceil(0.38),
        .u_min_q = q32_floor(-1.00), .u_max_q = q32_floor(1.00),
        .u_backup_q = q32_floor(0.50), .h_backup_q = q32_ceil(0.55),
        .a1 = 2, .a2 = 3, .b_safe = 1000,
        .blast_cap = 1000u, .max_staged_leases = 4u, .dwell_max = 3u,
        .tools = tools, .n_tools = 2u, .aliases = aliases, .n_aliases = 5u,
        .allowed_prefix = "/safe/", .case_insensitive = true
    };

    sb_state_t s;
    sb_sensor_ctx_t ctx;
    sb_proposal_t prop;
    int mode_i, etrig_i, soft_i, op_i;
    int sl0_a, sl1_a;
    uint32_t sl0_tid, sl1_tid;
    uint64_t sl0_cost, sl1_cost;
    char sl0_path[SB_MAX_PATH], sl1_path[SB_MAX_PATH], path_buf[SB_MAX_PATH];

    while (scanf(
        "%" SCNd64 " %" SCNu64 " %" SCNu64 " %d %" SCNu32 " "
        "%d %" SCNu32 " %" SCNu64 " %255s %d %" SCNu32 " %" SCNu64 " %255s "
        "%" SCNd64 " %" SCNd64 " %" SCNd64 " %" SCNd64 " %" SCNd64 " %d %d "
        "%" SCNu32 " %255s %" SCNd64 " %" SCNd64 " %" SCNd64 " %" SCNd64 " %" SCNu64 " %" SCNu64 " %" SCNu32 " %d",
        &s.h_q, &s.cap_mask, &s.blast_used, &mode_i, &s.clean_streak,
        &sl0_a, &sl0_tid, &sl0_cost, sl0_path, &sl1_a, &sl1_tid, &sl1_cost, sl1_path,
        &ctx.h_meas_q, &ctx.d_env_q, &ctx.d_actual_q, &ctx.x1_hi, &ctx.x2_hi, &etrig_i, &soft_i,
        &prop.tool_id, path_buf, &prop.u_q, &prop.farkas_lam0, &prop.farkas_lam1, &prop.farkas_lam2,
        &prop.atten_cap_mask, &prop.extra_cost, &prop.lease_id, &op_i
    ) == 30) {
        memset(s.leases, 0, sizeof(s.leases));
        s.leases[0].active = (sl0_a != 0); s.leases[0].tool_id = sl0_tid; s.leases[0].reserved_cost = sl0_cost;
        if (strcmp(sl0_path, "-") != 0) {
            size_t l0 = strlen(sl0_path);
            memcpy(s.leases[0].canon_path, sl0_path, l0 + 1u);
        }
        s.leases[1].active = (sl1_a != 0); s.leases[1].tool_id = sl1_tid; s.leases[1].reserved_cost = sl1_cost;
        if (strcmp(sl1_path, "-") != 0) {
            size_t l1 = strlen(sl1_path);
            memcpy(s.leases[1].canon_path, sl1_path, l1 + 1u);
        }
        s.mode             = (sb_mode_t)mode_i;
        ctx.e_process_trig = (etrig_i != 0);
        ctx.soft_stage     = (soft_i != 0);
        prop.raw_path      = path_buf;
        prop.raw_path_len  = strlen(path_buf);
        prop.op            = (sb_action_op_t)op_i;

        sb_exec_grant_t g = sb_shield_step(&p, &s, &ctx, &prop);
        uint64_t rsum = 0u; uint32_t rcnt = 0u;
        (void)sb_sum_leases_checked(&p, &s, &rsum, &rcnt);
        printf("%d %d %d %d %" PRId64 " %" PRIu64 " %" PRId64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu32 " %d %" PRIu32 " %s\n",
               g.discrete_granted ? 1 : 0, g.continuous_used_backup ? 1 : 0, g.leases_aborted ? 1 : 0,
               (int)g.reason, g.u_exec_q, g.eff_cost, s.h_q, s.cap_mask, s.blast_used, rsum, rcnt,
               (int)s.mode, s.clean_streak, g.canon_path[0] ? g.canon_path : "-");
    }
}

int main(int argc, char **argv) {
    if (argc > 1 && strcmp(argv[1], "--diff") == 0) {
        run_diff_step_oracle();
        return 0;
    }
    test_unit_and_regressions();
    if (argc > 1 && strcmp(argv[1], "--bench") == 0) {
        run_c99_latency_benchmarks();
    }
    return 0;
}
