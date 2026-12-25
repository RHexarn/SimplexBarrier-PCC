/*
 * Auditor-Carbon v6 Round-3 Comprehensive C99 Re-Audit Verifier
 * Verifies every Round-1 & Round-2 exploit vector (V6-H1, V6-H2, V6-H3A/B/C, V6-H4, V6-M1, V6-M2)
 * is 100% neutralized, plant remains strictly safe (h_real > 0), and honest frames recover cleanly.
 */
#define _DEFAULT_SOURCE

#include <assert.h>
#include <inttypes.h>
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "simplex_barrier_pcc.h"
#include "sb_exec_shim.h"

static int64_t q32_floor(double x) { return (int64_t)floor(x * (double)SB_SCALE_Q32); }
static int64_t q32_ceil(double x)  { return (int64_t)ceil(x * (double)SB_SCALE_Q32); }

static sb_policy_t make_policy(const sb_tool_rule_t *tools, size_t n_tools) {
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
    p.max_h_jump_q      = q32_ceil(0.25);
    p.blast_cap         = 1000u;
    p.max_staged_leases = 4u;
    p.dwell_max         = 3u;
    p.tools             = tools;
    p.n_tools           = n_tools;
    p.allowed_prefix    = "/safe/";
    p.case_insensitive  = false;
    assert(sb_policy_valid(&p));
    return p;
}

static sb_proposal_t make_prop(uint32_t tool_id, int64_t u_q) {
    sb_proposal_t prop;
    memset(&prop, 0, sizeof(prop));
    prop.tool_id        = tool_id;
    prop.raw_path       = "/safe/ok.txt";
    prop.raw_path_len   = 12u;
    prop.u_q            = u_q;
    prop.farkas_lam0    = 1;
    prop.farkas_lam[0]  = 2;
    prop.farkas_lam[1]  = 3;
    prop.atten_cap_mask = 0x03ULL;
    prop.op             = SB_OP_COMMIT;
    return prop;
}

int main(void) {
    const sb_tool_rule_t tools[] = {
        { .tool_id = 1u, .req_cap = 0x01ULL, .min_cost = 0u,  .is_irreversible = false, .requires_path = true },
        { .tool_id = 2u, .req_cap = 0x02ULL, .min_cost = 50u, .is_irreversible = true,  .requires_path = true }
    };
    sb_policy_t p = make_policy(tools, 2u);

    /* 1. Verify V6-H1 + V6-H2 + V6-H3A/B/C all fail-safe WITHOUT inflating st.h_q or poisoning seq */
    double h_real = 0.05;
    const double d_true = 0.35;
    sb_state_t st;
    sb_state_init(&st, q32_floor(h_real), 0x03ULL);
    sb_proposal_t prop_ok = make_prop(1u, q32_floor(0.39));
    sb_proposal_t prop_crash = make_prop(1u, q32_floor(-1.00));

    sb_sensor_ctx_t ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.h_meas_q[0] = q32_floor(h_real); ctx.h_meas_alt_q[0] = q32_floor(h_real);
    ctx.d_env_q[0]  = q32_ceil(0.38);    ctx.d_actual_q[0]   = q32_ceil(d_true);
    ctx.x_hi[0]     = 100;               ctx.x_hi[1]         = 100;
    ctx.sensor_seq  = 1u;

    sb_exec_grant_t g1 = sb_shield_step(&p, &st, &ctx, &prop_ok);
    assert(g1.discrete_granted);
    h_real += (double)g1.u_exec_q / (double)SB_SCALE_Q32 - d_true;
    const int64_t trusted_hq = st.h_q[0];

    /* Attack H1 + H2: Upward jump with UINT64_MAX */
    sb_sensor_ctx_t atk_jump = ctx;
    atk_jump.sensor_seq = UINT64_MAX;
    atk_jump.h_meas_q[0] = q32_floor(10.0);
    atk_jump.h_meas_alt_q[0] = q32_floor(10.0);
    sb_exec_grant_t gj = sb_shield_step(&p, &st, &atk_jump, &prop_ok);
    assert(gj.reason == SB_ERR_INVALID_SENSOR && st.h_q[0] == trusted_hq && st.last_sensor_seq == 1u);
    h_real += (double)gj.u_exec_q / (double)SB_SCALE_Q32 - d_true;

    /* Attack H3A: Skew-rejected primary spoof (seq=0 and seq=2) */
    for (uint64_t q = 0u; q <= 2u; q += 2u) {
        sb_sensor_ctx_t atk_sk = ctx;
        atk_sk.sensor_seq = q;
        atk_sk.h_meas_q[0] = q32_floor(10.0);
        atk_sk.h_meas_alt_q[0] = trusted_hq;
        sb_exec_grant_t gs = sb_shield_step(&p, &st, &atk_sk, &prop_ok);
        assert(gs.reason == SB_ERR_INVALID_SENSOR && st.h_q[0] == trusted_hq && st.last_sensor_seq == 1u);
        h_real += (double)gs.u_exec_q / (double)SB_SCALE_Q32 - d_true;
    }

    /* Attack H3B: Replayed & fresh (hm = 2^60 + 1, da = -2^60) */
    for (uint64_t q = 0u; q <= 2u; q += 2u) {
        sb_sensor_ctx_t atk_b2 = ctx;
        atk_b2.sensor_seq = q;
        atk_b2.h_meas_q[0] = SB_DOMAIN_LIMIT_Q32 + 1;
        atk_b2.d_actual_q[0] = -SB_DOMAIN_LIMIT_Q32;
        sb_exec_grant_t gb = sb_shield_step(&p, &st, &atk_b2, &prop_ok);
        assert(gb.reason == SB_ERR_INVALID_SENSOR && st.h_q[0] == trusted_hq && st.last_sensor_seq == 1u);
        h_real += (double)gb.u_exec_q / (double)SB_SCALE_Q32 - d_true;
    }

    /* Attack H3C: 8x same-seq x_hi = -1 ratchet attempts */
    for (int i = 0; i < 8; i++) {
        sb_sensor_ctx_t atk_r = ctx;
        atk_r.sensor_seq = 2u;
        atk_r.x_hi[0] = -1;
        int64_t hm = st.h_q[0] + p.u_max_q + p.max_h_jump_q;
        atk_r.h_meas_q[0] = hm; atk_r.h_meas_alt_q[0] = hm;
        sb_exec_grant_t gr = sb_shield_step(&p, &st, &atk_r, &prop_ok);
        assert(gr.reason == SB_ERR_INVALID_SENSOR && st.h_q[0] == trusted_hq && st.last_sensor_seq == 1u);
    }

    /* Sustained spoof 10.0 + u=-1.00 crash attempt stays strictly BLOCKED in BACKUP, plant safe > 0! */
    for (uint64_t q = 2u; q <= 7u; q++) {
        sb_sensor_ctx_t sp = ctx;
        sp.sensor_seq = q;
        sp.h_meas_q[0] = q32_floor(10.0);
        sp.h_meas_alt_q[0] = q32_floor(10.0);
        sb_exec_grant_t gc = sb_shield_step(&p, &st, &sp, &prop_crash);
        assert(!gc.discrete_granted && gc.reason == SB_ERR_INVALID_SENSOR && gc.u_exec_q == p.u_backup_q);
        assert(st.mode == SB_MODE_BACKUP && st.h_q[0] == trusted_hq && st.last_sensor_seq == 1u);
        h_real += (double)gc.u_exec_q / (double)SB_SCALE_Q32 - d_true;
    }
    assert(h_real > 1.0);

    /* 2. Verify V6-H4: Single negative sensor glitch at h=2.0 preserves st.h_q and recovers cleanly! */
    sb_state_init(&st, q32_floor(2.00), 0x03ULL);
    sb_sensor_ctx_t ch = ctx;
    ch.h_meas_q[0] = q32_floor(2.00); ch.h_meas_alt_q[0] = q32_floor(2.00);
    ch.d_env_q[0]  = q32_ceil(0.05);  ch.d_actual_q[0]   = q32_ceil(0.02);
    ch.sensor_seq  = 1u;
    assert(sb_shield_step(&p, &st, &ch, &prop_ok).discrete_granted);
    int64_t h2_trust = st.h_q[0];

    sb_sensor_ctx_t c_neg = ch; c_neg.sensor_seq = 2u; c_neg.h_meas_q[0] = -1;
    assert(sb_shield_step(&p, &st, &c_neg, &prop_ok).reason == SB_ERR_INVALID_SENSOR);
    assert(st.h_q[0] == h2_trust && st.last_sensor_seq == 1u);

    for (uint64_t q = 2u; q <= 4u; q++) {
        ch.sensor_seq = q;
        ch.h_meas_q[0] = h2_trust + q32_floor(0.48);
        ch.h_meas_alt_q[0] = ch.h_meas_q[0];
        (void)sb_shield_step(&p, &st, &ch, &prop_ok);
    }
    assert(st.mode == SB_MODE_ACTIVE);
    ch.sensor_seq = 5u;
    assert(sb_shield_step(&p, &st, &ch, &prop_ok).discrete_granted);

    /* 3. Verify V6-M1 (audit_seq == UINT64_MAX rejected + saturates without chain break) */
    sb_state_init(&st, q32_floor(1.0), 0x03ULL);
    st.audit_seq = UINT64_MAX;
    uint64_t r = 0u; uint32_t a = 0u;
    assert(!sb_state_valid(&p, &st, &r, &a));
    sb_exec_grant_t gm = sb_shield_step(&p, &st, &ch, &prop_ok);
    assert(!gm.discrete_granted && gm.reason == SB_ERR_INVALID_STATE && st.audit_seq == UINT64_MAX);

    /* 4. Verify V6-M2 (sb_concurrent_step_auto_seq never triggers spurious replay) */
    sb_state_t init_st;
    sb_state_init(&init_st, q32_floor(1.0), 0x03ULL);
    sb_concurrent_shield_t cs;
    assert(sb_concurrent_init(&cs, &p, &init_st) == 0);
    sb_proposal_t p_stg = prop_ok;
    p_stg.tool_id = 2u; p_stg.extra_cost = 200u; p_stg.lease_id = 0u; p_stg.op = SB_OP_STAGE_LEASE;
    assert(sb_concurrent_step_auto_seq(&cs, ch, &p_stg).discrete_granted);
    ch.sensor_seq = 0u; /* caller-supplied stale seq ignored by auto_seq! */
    assert(sb_concurrent_step_auto_seq(&cs, ch, &prop_ok).discrete_granted);
    sb_state_t snap;
    assert(sb_concurrent_snapshot(&cs, &snap));
    assert(snap.mode == SB_MODE_ACTIVE && snap.leases[0].active && snap.last_sensor_seq == 2u);
    assert(sb_concurrent_verify_audit(&cs));
    sb_concurrent_destroy(&cs);

    assert(sb_audit_verify_chain(&snap));
    printf("[C99 R3 VERIFICATION PASS] V6-H1, V6-H2, V6-H3A/B/C, V6-H4, V6-M1, V6-M2 all neutralized!\n");
    return 0;
}
