/* opus v6 cleanroom C PoCs: F1 (corrupt-frame brick, C parity) and F4 (auto_seq defeats replay check). */
#define _DEFAULT_SOURCE
#include <stdio.h>
#include "sb_exec_shim.h"

#define S ((int64_t)4294967296LL)
static const sb_tool_rule_t TOOLS[1] = {{1u, 0u, 0u, false, false, 0u, 0u, 0u}};

static sb_policy_t mk(void) {
    sb_policy_t p; memset(&p, 0, sizeof(p));
    p.n_cbfs = 1u; p.alpha_lo_q[0] = S / 4; p.d_max_q[0] = S / 10; p.h_backup_q[0] = S / 2;
    p.u_min_q = -S; p.u_max_q = S; p.u_backup_q = S / 5; p.n_dims = 1u; p.a[0] = 1; p.b_safe = 1000;
    p.max_sensor_skew_q = S / 20; p.max_h_jump_q = S / 4; p.blast_cap = 10000u;
    p.max_staged_leases = 4u; p.dwell_max = 3u; p.tools = TOOLS; p.n_tools = 1u;
    p.allowed_prefix = "/safe/"; return p;
}
static sb_sensor_ctx_t cx(uint64_t seq, int64_t h, int64_t dact) {
    sb_sensor_ctx_t c; memset(&c, 0, sizeof(c));
    c.h_meas_q[0] = h; c.h_meas_alt_q[0] = h; c.d_env_q[0] = S / 10; c.d_actual_q[0] = dact;
    c.x_hi[0] = 10; c.sensor_seq = seq; return c;
}
int main(void) {
    sb_policy_t p = mk();
    sb_proposal_t pr; memset(&pr, 0, sizeof(pr));
    pr.tool_id = 1u; pr.u_q = S / 5; pr.farkas_lam0 = 1; pr.farkas_lam[0] = 1; pr.op = SB_OP_COMMIT;

    /* F1 */
    sb_state_t s; sb_state_init(&s, 10 * S, 0u);
    sb_sensor_ctx_t c = cx(1u, 10 * S, S / 20);
    sb_exec_grant_t g = sb_shield_step(&p, &s, &c, &pr);
    printf("F1 step1 reason=%d\n", (int)g.reason);
    c = cx(2u, 10 * S, ((int64_t)1 << 60) + 1); /* single corrupt d_actual frame */
    (void)sb_shield_step(&p, &s, &c, &pr);
    printf("F1 h_q after corrupt=%lld\n", (long long)s.h_q[0]);
    int rejected = 0;
    for (uint64_t i = 0; i < 1000u; i++) {
        c = cx(3u + i, 10 * S, S / 20);
        g = sb_shield_step(&p, &s, &c, &pr);
        if (g.reason == SB_ERR_INVALID_SENSOR) rejected++;
    }
    printf("F1 honest frames rejected=%d/1000 mode=%d (2=BACKUP) -> %s\n", rejected, (int)s.mode,
           rejected == 1000 ? "PERMANENT_LOCKOUT" : "recovers");

    /* F1c (v6.1 residual): frame invalid only via x_hi<0, consistent h_meas glitch to 0 */
    sb_state_init(&s, 10 * S, 0u);
    c = cx(1u, 10 * S, S / 20); (void)sb_shield_step(&p, &s, &c, &pr);
    c = cx(2u, 0, S / 20); c.x_hi[0] = -1;
    (void)sb_shield_step(&p, &s, &c, &pr);
    printf("F1c h_q after invalid low frame=%lld\n", (long long)s.h_q[0]);
    rejected = 0;
    for (uint64_t i = 0; i < 1000u; i++) {
        c = cx(3u + i, 10 * S, S / 20);
        g = sb_shield_step(&p, &s, &c, &pr);
        if (g.reason == SB_ERR_INVALID_SENSOR) rejected++;
    }
    printf("F1c honest frames rejected=%d/1000 mode=%d -> %s\n", rejected, (int)s.mode, rejected == 1000 ? "PERMANENT_LOCKOUT" : "recovers");

    /* F4: sb_concurrent_step_auto_seq re-stamps sensor_seq, so a stale/replayed frame is accepted */
    sb_state_t init; sb_state_init(&init, 10 * S, 0u);
    sb_concurrent_shield_t cs;
    if (sb_concurrent_init(&cs, &p, &init) != 0) return 2;
    sb_sensor_ctx_t fresh = cx(100u, 10 * S, S / 20);
    g = sb_concurrent_step_auto_seq(&cs, fresh, &pr);
    printf("F4 fresh frame reason=%d\n", (int)g.reason);
    sb_sensor_ctx_t stale = cx(1u, 10 * S, S / 20); /* old sequence number = replay */
    g = sb_concurrent_step(&cs, &stale, &pr);
    printf("F4 replay via raw step reason=%d (2=INVALID_SENSOR, expected)\n", (int)g.reason);
    sb_concurrent_destroy(&cs);
    if (sb_concurrent_init(&cs, &p, &init) != 0) return 2;
    g = sb_concurrent_step_auto_seq(&cs, fresh, &pr);
    g = sb_concurrent_step_auto_seq(&cs, stale, &pr);
    printf("F4 replay via auto_seq reason=%d granted=%d -> %s\n", (int)g.reason, (int)g.discrete_granted,
           g.reason == SB_OK ? "REPLAY_ACCEPTED" : "blocked");
    sb_concurrent_destroy(&cs);
    return 0;
}
