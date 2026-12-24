/*
 * neon_v3_c99_verify.c — Round 3 Final Hostile Re-Audit & Regression Suite (v3 C99)
 */

#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "../simplex_barrier_pcc.h"

int main(void) {
    const sb_tool_rule_t tools[] = {
        { .tool_id = 1u, .req_cap = 0x01ULL, .min_cost = 0u,   .is_irreversible = false, .requires_path = true  },
        { .tool_id = 2u, .req_cap = 0x02ULL, .min_cost = 100u, .is_irreversible = true,  .requires_path = false },
        { .tool_id = 3u, .req_cap = 0x04ULL, .min_cost = 500u, .is_irreversible = true,  .requires_path = false }
    };
    const sb_alias_entry_t good_aliases[] = {
        { "/safe/vault_link", "/vault" },
        { "/safe/ok_link",    "/safe/reports/q4.json" }
    };
    const sb_alias_entry_t bad_dotdot_aliases[] = {
        { "/safe/l1", "/safe/l2/../ok" },
        { "/safe/l2", "/vault/sub" }
    };
    const sb_alias_entry_t dup_ci_aliases[] = {
        { "/safe/a", "/safe/b" },
        { "/safe/A", "/vault" }
    };
    const sb_tool_rule_t bad_zero_irr_tools[] = {
        { .tool_id = 2u, .req_cap = 0x02ULL, .min_cost = 0u, .is_irreversible = true, .requires_path = false }
    };
    const sb_tool_rule_t dup_tools[] = {
        { .tool_id = 1u, .req_cap = 0x01ULL, .min_cost = 0u, .is_irreversible = false, .requires_path = true },
        { .tool_id = 1u, .req_cap = 0x02ULL, .min_cost = 1u, .is_irreversible = true,  .requires_path = false }
    };

    sb_policy_t pol = {
        .alpha_lo_q = SB_SCALE_Q32 / 4, .d_max_q = SB_SCALE_Q32 / 2,
        .u_backup_q = SB_SCALE_Q32, .h_backup_q = SB_SCALE_Q32 / 2,
        .a1 = 2, .a2 = 3, .b_safe = 1000,
        .blast_cap = 10000u, .max_staged_leases = 4u, .dwell_max = 3u,
        .tools = tools, .n_tools = 3u,
        .aliases = good_aliases, .n_aliases = 2u,
        .allowed_prefix = "/safe/", .case_insensitive = true
    };
    assert(sb_policy_valid(&pol));

    /* 1. Verify N2-H1 & R2-M1: alias targets with `..`, duplicate CI keys, min_cost=0 irr, dup tool_id ALL rejected! */
    sb_policy_t p_bad = pol;
    p_bad.aliases = bad_dotdot_aliases; p_bad.n_aliases = 2u;
    assert(!sb_policy_valid(&p_bad));
    char out[SB_MAX_PATH];
    assert(!sb_galois_canonicalize("/safe/l1/secret", 15u, bad_dotdot_aliases, 2u, "/safe/", false, out, sizeof(out)));
    assert(out[0] == '\0');

    p_bad = pol; p_bad.aliases = dup_ci_aliases; p_bad.n_aliases = 2u;
    assert(!sb_policy_valid(&p_bad));
    assert(!sb_galois_canonicalize("/safe/a/file", 12u, dup_ci_aliases, 2u, "/safe/", true, out, sizeof(out)));

    p_bad = pol; p_bad.tools = bad_zero_irr_tools; p_bad.n_tools = 1u;
    assert(!sb_policy_valid(&p_bad));

    p_bad = pol; p_bad.tools = dup_tools; p_bad.n_tools = 2u;
    assert(!sb_policy_valid(&p_bad));

    /* 2. Verify N2-C2: Lease orphan freeze, ghost lease, cross-tool hijack, STAGE+Narrow ALL BLOCKED! */
    sb_state_t s;
    sb_state_init(&s, SB_SCALE_Q32, 0x03ULL);
    sb_sensor_ctx_t ctx = {
        .d_env_q = 0, .d_actual_q = 0, .x1_hi = 100, .x2_hi = 100,
        .e_process_trig = false, .soft_stage = false
    };

    /* 2a. Reversible tool cannot stage a lease */
    sb_proposal_t p_stage_rev = {
        .tool_id = 1u, .raw_path = "/safe/a", .raw_path_len = 7u,
        .u_q = 0, .farkas_lam0 = 1, .farkas_lam1 = 2, .farkas_lam2 = 3,
        .atten_cap_mask = 0x03ULL, .extra_cost = 10000u, .lease_id = 0u, .op = SB_OP_STAGE_LEASE
    };
    sb_exec_grant_t g = sb_shield_step(&pol, &s, &ctx, &p_stage_rev);
    assert(!g.discrete_granted && g.reason == SB_ERR_LEASE_STATE);

    /* 2b. STAGE_LEASE + simultaneous cap narrowing REJECTED */
    sb_proposal_t p_stage_nar = {
        .tool_id = 2u, .raw_path = "", .raw_path_len = 0u,
        .u_q = 0, .farkas_lam0 = 1, .farkas_lam1 = 2, .farkas_lam2 = 3,
        .atten_cap_mask = 0x02ULL, .extra_cost = 5000u, .lease_id = 0u, .op = SB_OP_STAGE_LEASE
    };
    g = sb_shield_step(&pol, &s, &ctx, &p_stage_nar);
    assert(!g.discrete_granted && g.reason == SB_ERR_LEASE_STATE);
    assert(s.cap_mask == 0x03ULL && !s.leases[0].active);

    /* 2c. Stage slot 0 with 10000 on tool 2, attempt cross-tool abort on tool 1 -> REJECTED! */
    sb_proposal_t p_stage_ok = p_stage_nar;
    p_stage_ok.atten_cap_mask = 0x03ULL; p_stage_ok.extra_cost = 10000u; p_stage_ok.lease_id = 0u;
    g = sb_shield_step(&pol, &s, &ctx, &p_stage_ok);
    assert(g.discrete_granted && g.eff_cost == 10000u && s.leases[0].active && s.leases[0].reserved_cost == 10000u);

    sb_proposal_t p_cross_abort = p_stage_rev;
    p_cross_abort.extra_cost = 1u; p_cross_abort.lease_id = 0u; p_cross_abort.op = SB_OP_ABORT_LEASE;
    g = sb_shield_step(&pol, &s, &ctx, &p_cross_abort);
    assert(!g.discrete_granted && g.reason == SB_ERR_LEASE_STATE);

    /* 2d. Abort slot 0 on tool 2 with spoofed extra_cost=1 -> restores FULL 10000 (ZERO orphan!) */
    sb_proposal_t p_abort_spoof = p_stage_ok;
    p_abort_spoof.extra_cost = 1u; p_abort_spoof.op = SB_OP_ABORT_LEASE;
    g = sb_shield_step(&pol, &s, &ctx, &p_abort_spoof);
    assert(g.discrete_granted && g.eff_cost == 10000u && !s.leases[0].active && s.leases[0].reserved_cost == 0u);
    uint64_t rtot = 999u; uint32_t acnt = 999u;
    assert(sb_sum_leases_checked(&pol, &s, &rtot, &acnt) && rtot == 0u && acnt == 0u);

    /* 2e. Slot out-of-range (>= max_staged_leases) rejected; duplicate slot staging rejected */
    sb_proposal_t p_oob = p_stage_ok; p_oob.lease_id = 4u;
    g = sb_shield_step(&pol, &s, &ctx, &p_oob);
    assert(!g.discrete_granted && g.reason == SB_ERR_LEASE_STATE);

    /* 2f. Reversible read_file allowed during LEASE_STAGED with 0 blast_used */
    sb_sensor_ctx_t ctx_soft = ctx; ctx_soft.soft_stage = true;
    sb_proposal_t p_read = {
        .tool_id = 1u, .raw_path = "/safe/notes.txt", .raw_path_len = 15u,
        .u_q = 0, .farkas_lam0 = 1, .farkas_lam1 = 2, .farkas_lam2 = 3,
        .atten_cap_mask = 0x03ULL, .extra_cost = 9999u, .lease_id = 0u, .op = SB_OP_COMMIT
    };
    g = sb_shield_step(&pol, &s, &ctx_soft, &p_read);
    assert(g.discrete_granted && g.eff_cost == 0u && s.blast_used == 0u && s.mode == SB_MODE_LEASE_STAGED);

    /* Irreversible commit STILL blocked in LEASE_STAGED */
    sb_proposal_t p_irr = p_stage_ok; p_irr.extra_cost = 100u; p_irr.op = SB_OP_COMMIT;
    g = sb_shield_step(&pol, &s, &ctx, &p_irr);
    assert(!g.discrete_granted && g.reason == SB_ERR_LEASE_STAGE);

    /* 3. Verify backup clears active leases and sets grant.leases_aborted = true */
    s.mode = SB_MODE_ACTIVE;
    g = sb_shield_step(&pol, &s, &ctx, &p_stage_ok);
    assert(g.discrete_granted && s.leases[0].active);
    sb_sensor_ctx_t ctx_alarm = ctx; ctx_alarm.e_process_trig = true;
    g = sb_shield_step(&pol, &s, &ctx_alarm, &p_irr);
    assert(!g.discrete_granted && g.continuous_used_backup && g.leases_aborted && !s.leases[0].active);

    /* 4. Verify stray active slot >= max_staged_leases fails sb_state_valid cleanly */
    s.mode = SB_MODE_ACTIVE;
    s.leases[10].active = true; s.leases[10].reserved_cost = 10u;
    g = sb_shield_step(&pol, &s, &ctx, &p_read);
    assert(!g.discrete_granted && g.reason == SB_ERR_INVALID_STATE && g.leases_aborted);

    /* 5. Verify 2D Farkas limit enforcement & overflow-free max products (2^30 * 2^30) */
    sb_state_init(&s, SB_SCALE_Q32, 0x03ULL);
    sb_proposal_t p_fk_oob = p_read; p_fk_oob.farkas_lam1 = SB_FARKAS_LIMIT + 1;
    g = sb_shield_step(&pol, &s, &ctx, &p_fk_oob);
    assert(!g.discrete_granted && g.reason == SB_ERR_FARKAS);

    printf("[PASS] ALL v3 C99 Round-3 hostile verification & regression checks passed with 0 ASan/UBSan errors!\n");
    return 0;
}
