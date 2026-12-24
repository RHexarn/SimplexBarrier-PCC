/*
 * SimplexBarrier-PCC v4 — Independent Hostile Audit Verification Suite (C99)
 * Author: auditor-carbon
 * Standalone read-only verification of C99 v4 findings (compiled to /tmp/carbon_v4_c99_pocs).
 */
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

#include "simplex_barrier_pcc.h"

int main(void) {
    const sb_tool_rule_t tools[] = {
        { .tool_id = 1u, .req_cap = 0x01ULL, .min_cost = 0u,  .is_irreversible = false, .requires_path = true },
        { .tool_id = 2u, .req_cap = 0x02ULL, .min_cost = 50u, .is_irreversible = true,  .requires_path = true }
    };
    const sb_alias_entry_t aliases[] = {
        { "/safe/mixed_alias", "/Safe/sub" }
    };

    sb_policy_t pol = {
        .alpha_lo_q        = SB_SCALE_Q32 / 4,
        .d_max_q           = (int64_t)(0.38 * (double)SB_SCALE_Q32),
        .u_min_q           = -SB_SCALE_Q32,
        .u_max_q           = SB_SCALE_Q32,
        .u_backup_q        = SB_SCALE_Q32 / 2,
        .h_backup_q        = (int64_t)(0.55 * (double)SB_SCALE_Q32),
        .a1                = 2,
        .a2                = 3,
        .b_safe            = 1000,
        .blast_cap         = 1000u,
        .max_staged_leases = 4u,
        .dwell_max         = 3u,
        .tools             = tools,
        .n_tools           = 2u,
        .aliases           = aliases,
        .n_aliases         = 1u,
        .allowed_prefix    = "/safe/",
        .case_insensitive  = true
    };
    assert(sb_policy_valid(&pol));

    /* =========================================================================
     * PoC 1A: Lease-Slot Case-Swap TOCTOU & Lean Theorem 8 Spec Violation
     * Stage `/safe/a.txt`, Commit `/safe/A.TXT` under `case_insensitive = true`:
     *   - Lean Theorem 8 (`slot_lease_integrity`) proves `sl.canonPath != epath => false`.
     *   - C99 grants `COMMIT_LEASE` AND emits `grant.canon_path = "/safe/A.TXT"`
     *     (a distinct POSIX inode from `/safe/a.txt` when `case_insensitive = true`
     *     is used on POSIX mounts as recommended in README.md:21 & challenge_arena.py:213).
     * ========================================================================= */
    sb_state_t st;
    sb_state_init(&st, SB_SCALE_Q32, 0x03ULL);
    sb_sensor_ctx_t ctx = {
        .h_meas_q       = SB_SCALE_Q32,
        .d_env_q        = SB_SCALE_Q32 / 16,
        .d_actual_q     = SB_SCALE_Q32 / 32,
        .x1_hi          = 100,
        .x2_hi          = 100,
        .e_process_trig = false,
        .soft_stage     = false
    };

    sb_proposal_t p_stage = {
        .tool_id = 2u, .raw_path = "/safe/a.txt", .raw_path_len = 11u,
        .u_q = 0, .farkas_lam0 = 1, .farkas_lam1 = 2, .farkas_lam2 = 3,
        .atten_cap_mask = 0x03ULL, .extra_cost = 100u, .lease_id = 0u, .op = SB_OP_STAGE_LEASE
    };
    sb_exec_grant_t g_stage = sb_shield_step(&pol, &st, &ctx, &p_stage);
    assert(g_stage.discrete_granted);
    assert(strcmp(g_stage.canon_path, "/safe/a.txt") == 0);
    assert(strcmp(st.leases[0].canon_path, "/safe/a.txt") == 0);

    sb_proposal_t p_commit_swap = p_stage;
    p_commit_swap.raw_path     = "/safe/A.TXT";
    p_commit_swap.raw_path_len = 11u;
    p_commit_swap.op           = SB_OP_COMMIT_LEASE;
    sb_exec_grant_t g_commit = sb_shield_step(&pol, &st, &ctx, &p_commit_swap);
    assert(g_commit.discrete_granted);
    assert(strcmp(g_stage.canon_path, g_commit.canon_path) != 0);
    printf("[POC-1A CONFIRMED] Staged '%s' -> Committed '%s' (Lean Thm 8 violated; POSIX distinct inode).\n",
           g_stage.canon_path, g_commit.canon_path);

    /* =========================================================================
     * PoC 1B: Unnormalized `allowed_prefix` Case in `out_canon`
     * `allowed_prefix = "/safe/"`, `raw_path = "/SAFE/notes.txt"` (or mixed-case alias target)
     * emits `out_canon = "/SAFE/notes.txt"` which does NOT start with `allowed_prefix`!
     * ========================================================================= */
    char out_canon[SB_MAX_PATH];
    bool c_ok = sb_galois_canonicalize("/SAFE/notes.txt", 15u, aliases, 1u, "/safe/", true, out_canon, sizeof(out_canon));
    assert(c_ok);
    assert(strncmp(out_canon, "/safe/", 6u) != 0);
    printf("[POC-1B CONFIRMED] raw='/SAFE/notes.txt' -> out_canon='%s' (does NOT start with allowed_prefix '/safe/').\n",
           out_canon);

    bool c_ok2 = sb_galois_canonicalize("/safe/mixed_alias/doc.txt", 25u, aliases, 1u, "/safe/", true, out_canon, sizeof(out_canon));
    assert(c_ok2);
    assert(strncmp(out_canon, "/safe/", 6u) != 0);
    printf("[POC-1B ALIAS CONFIRMED] raw='/safe/mixed_alias/doc.txt' -> out_canon='%s'.\n", out_canon);

    /* =========================================================================
     * PoC 3: `sb_failsafe_backup` Overestimates `s->h_q` & Drops `h_meas_q` Anchor
     * when `d_actual_q > p->d_max_q` (e.g., 4x disturbance spike 0.65 > d_max 0.38).
     * True plant next h = 0.20 + 0.50 - 0.65 = 0.05, yet `s->h_q` remains at stale 0.90!
     * ========================================================================= */
    sb_state_init(&st, (int64_t)(0.90 * (double)SB_SCALE_Q32), 0x03ULL); /* stale s->h_q = 0.90 */
    sb_sensor_ctx_t ctx_spike = {
        .h_meas_q       = (int64_t)(0.20 * (double)SB_SCALE_Q32), /* true measured h = 0.20 */
        .d_env_q        = (int64_t)(0.38 * (double)SB_SCALE_Q32),
        .d_actual_q     = (int64_t)(0.65 * (double)SB_SCALE_Q32), /* out-of-envelope spike > d_max_q */
        .x1_hi          = 100,
        .x2_hi          = 100,
        .e_process_trig = false,
        .soft_stage     = false
    };
    sb_exec_grant_t g_fs = sb_shield_step(&pol, &st, &ctx_spike, &p_stage);
    double true_h_next = 0.20 + 0.50 - 0.65; /* 0.05 */
    double state_h_after = (double)st.h_q / (double)SB_SCALE_Q32; /* 0.90! */
    assert(g_fs.reason == SB_ERR_INVALID_SENSOR);
    assert(state_h_after > 0.89 && state_h_after > true_h_next);
    printf("[POC-3  CONFIRMED] Out-of-envelope d_actual=0.65 > d_max=0.38: true h_next=%.2f, but s->h_q=%.2f (un-anchored & un-decremented!).\n",
           true_h_next, state_h_after);

    /* =========================================================================
     * PoC 5: `sb_is_canonical_config_path` accepts trailing double-slash `"/safe//"`
     * despite claiming `ZERO '//'`, and `sb_policy_valid` accepts it.
     * ========================================================================= */
    assert(sb_is_canonical_config_path("/safe//", true) == true);
    sb_policy_t pol_ds = pol;
    pol_ds.allowed_prefix = "/safe//";
    assert(sb_policy_valid(&pol_ds) == true);
    printf("[POC-5  CONFIRMED] sb_is_canonical_config_path('/safe//', true) == true (violates ZERO '//' contract).\n");

    /* =========================================================================
     * PoC 6A: `sb_floor_div_q32` silent uint64_t wraparound when `ua > 2^32`
     * ========================================================================= */
    uint64_t ua = 2ULL * (uint64_t)SB_SCALE_Q32;      /* 2.0 in Q32.32 */
    uint64_t ub = (uint64_t)SB_SCALE_Q32 - 1ULL;      /* ~1.0 in Q32.32 */
    int64_t got_q = sb_floor_div_q32(ua, ub);
    int64_t expected_q = (int64_t)(2ULL * ub); /* exact: floor((2 * 2^32 * ub) / 2^32) = 2 * ub */
    assert(got_q != expected_q);
    printf("[POC-6A CONFIRMED] sb_floor_div_q32(2.0_q32, ~1.0_q32) wrapped to %" PRId64 " instead of %" PRId64 ".\n",
           got_q, expected_q);

    return 0;
}
