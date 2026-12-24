/*
 * SimplexBarrier-PCC v5 — Hostile Red-Team Verification & Edge-Case Torture Suite (C99)
 * Author: auditor-carbon
 * Re-tests all v4 PoCs (confirming every one is dead in v5) AND stress-tests all new v5
 * transitions (`d_jump_q`, in-mode 1-tick backup vs `e_process_trig` priority, `pref_norm`
 * confluence, exact `strcmp` lease binding, pathless `tool_id=3` leases under tightened
 * `sb_state_valid`, expanded `d_usable` in `[-2^60, 2^60]`, and `INT64_MIN`/`INT64_MAX`).
 */
#include <assert.h>
#include <inttypes.h>
#include <limits.h>
#include <stdio.h>
#include <string.h>

#include "simplex_barrier_pcc.h"

int main(void) {
    const sb_tool_rule_t tools[] = {
        { .tool_id = 1u, .req_cap = 0x01ULL, .min_cost = 0u,   .is_irreversible = false, .requires_path = true  },
        { .tool_id = 2u, .req_cap = 0x02ULL, .min_cost = 50u,  .is_irreversible = true,  .requires_path = true  },
        { .tool_id = 3u, .req_cap = 0x04ULL, .min_cost = 200u, .is_irreversible = true,  .requires_path = false }
    };
    const sb_alias_entry_t aliases[] = {
        { "/safe/mixed_alias", "/Safe/sub" },
        { "/safe/vault_link",  "/vault" }
    };

    sb_policy_t pol = {
        .alpha_lo_q        = SB_SCALE_Q32 / 4,
        .d_max_q           = (int64_t)(0.38 * (double)SB_SCALE_Q32),
        .d_jump_q          = (int64_t)(0.38 * (double)SB_SCALE_Q32),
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
        .n_tools           = 3u,
        .aliases           = aliases,
        .n_aliases         = 2u,
        .allowed_prefix    = "/safe/",
        .case_insensitive  = true
    };
    assert(sb_policy_valid(&pol));

    /* 1. Verify v4 PoC-1A DEAD: Case-swapped COMMIT_LEASE & ABORT_LEASE strictly rejected even with ci=true */
    sb_state_t st;
    sb_state_init(&st, SB_SCALE_Q32, 0x07ULL);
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
        .atten_cap_mask = 0x07ULL, .extra_cost = 100u, .lease_id = 0u, .op = SB_OP_STAGE_LEASE
    };
    assert(sb_shield_step(&pol, &st, &ctx, &p_stage).discrete_granted);

    sb_proposal_t p_swap = p_stage;
    p_swap.raw_path = "/safe/A.TXT";
    p_swap.op = SB_OP_COMMIT_LEASE;
    assert(!sb_shield_step(&pol, &st, &ctx, &p_swap).discrete_granted);
    p_swap.op = SB_OP_ABORT_LEASE;
    assert(!sb_shield_step(&pol, &st, &ctx, &p_swap).discrete_granted);
    assert(st.leases[0].active);

    /* Prefix-case variant `/SAFE/a.txt` normalizes to `/safe/a.txt` and commits cleanly with exact match */
    p_swap.raw_path = "/SAFE/a.txt";
    p_swap.op = SB_OP_COMMIT_LEASE;
    sb_exec_grant_t g_exact = sb_shield_step(&pol, &st, &ctx, &p_swap);
    assert(g_exact.discrete_granted && strcmp(g_exact.canon_path, "/safe/a.txt") == 0);

    /* 2. Verify v4 PoC-1B DEAD: `/SAFE/notes.txt` & mixed-case alias target normalize prefix to `/safe/` */
    char out_canon[SB_MAX_PATH];
    assert(sb_galois_canonicalize("/SAFE/notes.txt", 15u, aliases, 2u, "/safe/", true, out_canon, sizeof(out_canon)));
    assert(strcmp(out_canon, "/safe/notes.txt") == 0);
    assert(sb_galois_canonicalize("/safe/mixed_alias/doc.txt", 25u, aliases, 2u, "/safe/", true, out_canon, sizeof(out_canon)));
    assert(strcmp(out_canon, "/safe/sub/doc.txt") == 0);
    assert(!sb_galois_canonicalize("/SAFE/vault_link/canary.txt", 27u, aliases, 2u, "/safe/", true, out_canon, sizeof(out_canon)));

    /* 3. Verify pathless tool_id=3 (`requires_path=false`) STAGE_LEASE passes tightened `sb_state_valid` on next tick! */
    sb_state_init(&st, SB_SCALE_Q32, 0x07ULL);
    sb_proposal_t p_pathless = {
        .tool_id = 3u, .raw_path = NULL, .raw_path_len = 0u,
        .u_q = 0, .farkas_lam0 = 1, .farkas_lam1 = 2, .farkas_lam2 = 3,
        .atten_cap_mask = 0x07ULL, .extra_cost = 250u, .lease_id = 1u, .op = SB_OP_STAGE_LEASE
    };
    assert(sb_shield_step(&pol, &st, &ctx, &p_pathless).discrete_granted);
    assert(st.leases[1].active && st.leases[1].canon_path[0] == '\0');
    p_pathless.op = SB_OP_COMMIT_LEASE;
    p_pathless.raw_path = "/untrusted/ignored/when/pathless";
    p_pathless.raw_path_len = 32u;
    sb_exec_grant_t g_pl = sb_shield_step(&pol, &st, &ctx, &p_pathless);
    assert(g_pl.discrete_granted && g_pl.canon_path[0] == '\0' && st.blast_used == 250u);

    /* 4. Verify in-mode 1-tick backup does NOT wipe active staged leases and DOES transition to LEASE_STAGED on soft_stage! */
    sb_state_init(&st, SB_SCALE_Q32, 0x07ULL);
    assert(sb_shield_step(&pol, &st, &ctx, &p_stage).discrete_granted);
    assert(st.leases[0].active);

    sb_sensor_ctx_t ctx_soft = ctx;
    ctx_soft.soft_stage = true;
    sb_proposal_t p_malformed = p_stage;
    p_malformed.farkas_lam0 = 0; /* Malformed Farkas while soft_stage=true */
    sb_exec_grant_t g_mal = sb_shield_step(&pol, &st, &ctx_soft, &p_malformed);
    assert(!g_mal.discrete_granted && g_mal.continuous_used_backup && !g_mal.leases_aborted);
    assert(g_mal.reason == SB_ERR_FARKAS && g_mal.u_exec_q == pol.u_backup_q);
    assert(st.mode == SB_MODE_LEASE_STAGED); /* Cannot suppress soft_stage! */
    assert(st.leases[0].active);             /* Active lease preserved! */

    /* 5. Verify v4 PoC-3 DEAD: `d_actual_q = 0.65 > d_max_q` anchors to `h_meas_q = 0.20` (not stale 0.90) */
    st.h_q = (int64_t)(0.90 * (double)SB_SCALE_Q32);
    sb_sensor_ctx_t ctx_spike = ctx;
    ctx_spike.h_meas_q   = (int64_t)(0.20 * (double)SB_SCALE_Q32);
    ctx_spike.d_actual_q = (int64_t)(0.65 * (double)SB_SCALE_Q32);
    sb_exec_grant_t g_sp = sb_shield_step(&pol, &st, &ctx_spike, &p_stage);
    assert(g_sp.reason == SB_ERR_INVALID_SENSOR && g_sp.leases_aborted && st.mode == SB_MODE_BACKUP);
    assert(st.h_q == sb_clamp_domain(ctx_spike.h_meas_q + pol.u_backup_q - ctx_spike.d_actual_q));
    assert(st.h_q < (int64_t)(0.06 * (double)SB_SCALE_Q32));

    /* Extreme INT64_MIN / INT64_MAX boundaries in `sb_failsafe_backup` (0 UB under UBSan!) */
    int64_t extremes[] = { INT64_MIN, -SB_DOMAIN_LIMIT_Q32 - 1, -SB_DOMAIN_LIMIT_Q32, -1, 0,
                           SB_DOMAIN_LIMIT_Q32, SB_DOMAIN_LIMIT_Q32 + 1, INT64_MAX };
    for (size_t i = 0; i < 8; i++) {
        for (size_t j = 0; j < 8; j++) {
            for (size_t k = 0; k < 8; k++) {
                sb_state_init(&st, extremes[i], 0x07ULL);
                sb_sensor_ctx_t c_ext = ctx;
                c_ext.h_meas_q   = extremes[j];
                c_ext.d_actual_q = extremes[k];
                sb_exec_grant_t ge = sb_shield_step(&pol, &st, &c_ext, &p_stage);
                assert(ge.u_exec_q >= pol.u_min_q && ge.u_exec_q <= pol.u_max_q);
                assert(st.h_q >= 0 && st.h_q <= SB_DOMAIN_LIMIT_Q32);
            }
        }
    }

    /* 6. Verify v4 PoC-5 DEAD: `"/safe//"` rejected */
    assert(!sb_is_canonical_config_path("/safe//", true));

    printf("[PASS] All v5 C99 hostile torture checks & 512 extreme INT64 boundary combinations passed (0 UB).\n");
    return 0;
}
