/*
 * neon_v2_c99_audit.c — Round 2 Hostile Audit C99 Verification & Exploit PoC (v2)
 */

#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "../simplex_barrier_pcc.h"

int main(void) {
    /* First verify Round-1 UBSan overflow bugs are FIXED in v2 */
    const sb_tool_rule_t tools[] = {
        { .tool_id = 1u, .req_cap = 0x01ULL, .min_cost = 1u,   .is_irreversible = false, .requires_path = true  },
        { .tool_id = 2u, .req_cap = 0x02ULL, .min_cost = 100u, .is_irreversible = true,  .requires_path = false }
    };
    const sb_alias_entry_t aliases[] = {
        { "/safe/l1", "/safe/l2/../ok" },
        { "/safe/l2", "/vault/sub"     }
    };
    sb_policy_t pol = {
        .alpha_lo_q        = SB_SCALE_Q32 / 4,
        .d_max_q           = SB_DOMAIN_LIMIT_Q32 - 1,
        .u_backup_q        = SB_DOMAIN_LIMIT_Q32,
        .h_backup_q        = 0,
        .a1                = 2,
        .a2                = 3,
        .b_safe            = 1000,
        .blast_cap         = 10000u,
        .max_staged_leases = 4u,
        .dwell_max         = 3u,
        .tools             = tools,
        .n_tools           = 2u,
        .aliases           = aliases,
        .n_aliases         = 2u,
        .allowed_prefix    = "/safe/",
        .case_insensitive  = false
    };
    assert(sb_policy_valid(&pol));

    /* Verify Round-1 backup overflow & INT64_MIN d_actual_q are now clamped/rejected without UB */
    sb_state_t st_ub = {
        .h_q = SB_DOMAIN_LIMIT_Q32, .cap_mask = 0x03ULL,
        .blast_used = 0u, .blast_reserved = 0u, .active_leases = 0u,
        .mode = SB_MODE_BACKUP, .clean_streak = 0u
    };
    sb_sensor_ctx_t ctx_ok = {
        .d_env_q = 0, .d_actual_q = 0, .x1_hi_q = 100, .x2_hi_q = 100,
        .e_process_trig = true, .soft_stage = false
    };
    sb_proposal_t idle = {
        .tool_id = 1u, .raw_path = "/safe/a", .raw_path_len = 7u,
        .u_q = 0, .farkas_lam0 = 1, .farkas_lam1 = 2, .farkas_lam2 = 3,
        .atten_cap_mask = 0x03ULL, .extra_cost = 1u, .op = SB_OP_COMMIT
    };
    for (int k = 0; k < 20; k++) {
        (void)sb_shield_step(&pol, &st_ub, &ctx_ok, &idle);
        assert(st_ub.h_q >= 0 && st_ub.h_q <= SB_DOMAIN_LIMIT_Q32);
    }
    sb_sensor_ctx_t ctx_bad_d = ctx_ok;
    ctx_bad_d.d_actual_q = INT64_MIN;
    sb_exec_grant_t g_bad = sb_shield_step(&pol, &st_ub, &ctx_bad_d, &idle);
    assert(g_bad.reason == SB_ERR_INVALID_SENSOR);
    printf("[R1-FIX-VERIFIED] C99 backup clamping & d_actual_q=INT64_MIN rejection passed under UBSan.\n");

    /* NOW DEMONSTRATE NEW ROUND-2 C99 EXPLOITS */
    sb_policy_t pol2 = pol;
    pol2.d_max_q = SB_SCALE_Q32 / 2;
    pol2.u_backup_q = SB_SCALE_Q32;
    sb_sensor_ctx_t ctx = {
        .d_env_q = 0, .d_actual_q = 0, .x1_hi_q = 100, .x2_hi_q = 100,
        .e_process_trig = false, .soft_stage = false
    };

    /* R2-C1: 2-step lease orphan freezes 9999/10000 with active_leases=0 */
    sb_state_t s = { .h_q = SB_SCALE_Q32, .cap_mask = 0x03ULL, .mode = SB_MODE_ACTIVE };
    sb_proposal_t p_stage = {
        .tool_id = 1u, .raw_path = "/safe/a", .raw_path_len = 7u,
        .u_q = 0, .farkas_lam0 = 1, .farkas_lam1 = 2, .farkas_lam2 = 3,
        .atten_cap_mask = 0x03ULL, .extra_cost = 10000u, .op = SB_OP_STAGE_LEASE
    };
    sb_proposal_t p_abort = p_stage;
    p_abort.extra_cost = 1u;
    p_abort.op = SB_OP_ABORT_LEASE;
    sb_exec_grant_t g1 = sb_shield_step(&pol2, &s, &ctx, &p_stage);
    sb_exec_grant_t g2 = sb_shield_step(&pol2, &s, &ctx, &p_abort);
    printf("[R2-EXPLOIT C99-1] STAGE(10000)->%d, ABORT(1)->%d => active_leases=%" PRIu32
           ", blast_used=%" PRIu64 ", blast_reserved=%" PRIu64 " (PERMANENTLY ORPHANED!)\n",
           (int)g1.reason, (int)g2.reason, s.active_leases, s.blast_used, s.blast_reserved);
    assert(g1.discrete_granted && g2.discrete_granted);
    assert(s.active_leases == 0u && s.blast_used == 0u && s.blast_reserved == 9999u);

    /* R2-C2: STAGE_LEASE + atten_cap_mask narrowing grants lease while wiping reservation */
    sb_state_t s2 = { .h_q = SB_SCALE_Q32, .cap_mask = 0x03ULL, .mode = SB_MODE_ACTIVE };
    sb_proposal_t p_narrow = {
        .tool_id = 2u, .raw_path = "", .raw_path_len = 0u,
        .u_q = 0, .farkas_lam0 = 1, .farkas_lam1 = 2, .farkas_lam2 = 3,
        .atten_cap_mask = 0x02ULL, .extra_cost = 10000u, .op = SB_OP_STAGE_LEASE
    };
    sb_exec_grant_t gn = sb_shield_step(&pol2, &s2, &ctx, &p_narrow);
    printf("[R2-EXPLOIT C99-2] STAGE+NARROW: discrete_granted=%d, eff_cost=%" PRIu64
           " YET kernel blast_reserved=%" PRIu64 ", active_leases=%" PRIu32 "!\n",
           (int)gn.discrete_granted, gn.eff_cost, s2.blast_reserved, s2.active_leases);
    assert(gn.discrete_granted && gn.eff_cost == 10000u && s2.blast_reserved == 0u && s2.active_leases == 0u);

    /* R2-C3: Second-order Galois alias target `..` collapses BEFORE resolving /safe/l2 */
    char out[SB_MAX_PATH];
    bool g_ok = sb_galois_canonicalize("/safe/l1/secret", 15u, aliases, 2u, "/safe/", false, out, sizeof(out));
    printf("[R2-EXPLOIT C99-3] sb_galois_canonicalize('/safe/l1/secret') -> ok=%d, out='%s' (POSIX realpath = /vault/ok/secret!)\n",
           (int)g_ok, out);
    assert(g_ok && strcmp(out, "/safe/ok/secret") == 0);

    return 0;
}
