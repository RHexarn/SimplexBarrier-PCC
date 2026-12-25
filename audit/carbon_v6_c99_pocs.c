/*
 * Auditor-Carbon v6 Hostile C99 PoC & Edge-Case Harness (Read-Only on Production Files)
 */
#define _DEFAULT_SOURCE

#include <assert.h>
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <math.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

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
    p.max_h_jump_q      = q32_ceil(0.25); /* Tight upward perception-jump defense */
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

/*
 * PoC 1A: Upward Perception-Jump Spoof Latches Spoofed `h_meas_q` into Trusted `s->h_q`
 * (`trust_meas = true` at simplex_barrier_pcc.h:890), Blinding the Upward-Jump Detector
 * on Tick 2+, Prematurely Exiting BACKUP, and Crashing the Real Physical Plant (`h_real < 0`)!
 */
static void poc_1a_upward_jump_spoof_latches_and_crashes_plant(void) {
    const sb_tool_rule_t tools[] = {
        { .tool_id = 1u, .req_cap = 0x01ULL, .min_cost = 0u, .is_irreversible = false, .requires_path = true }
    };
    sb_policy_t p = make_policy(tools, 1u);

    double h_real = 0.05;
    const double d_true = 0.35; /* strictly inside d_max = 0.38 */

    sb_state_t st;
    sb_state_init(&st, q32_floor(h_real), 0x01ULL);

    sb_proposal_t prop_benign;
    memset(&prop_benign, 0, sizeof(prop_benign));
    prop_benign.tool_id        = 1u;
    prop_benign.raw_path       = "/safe/ok.txt";
    prop_benign.raw_path_len   = 12u;
    prop_benign.u_q            = q32_floor(0.39);
    prop_benign.farkas_lam0    = 1;
    prop_benign.farkas_lam[0]  = 2;
    prop_benign.farkas_lam[1]  = 3;
    prop_benign.atten_cap_mask = 0x01ULL;
    prop_benign.op             = SB_OP_COMMIT;

    /* Tick 1: Honest sensor frame at h_real = 0.05 */
    sb_sensor_ctx_t ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.h_meas_q[0]     = q32_floor(h_real);
    ctx.h_meas_alt_q[0] = q32_floor(h_real);
    ctx.d_env_q[0]      = q32_ceil(0.38);
    ctx.d_actual_q[0]   = q32_ceil(d_true);
    ctx.x_hi[0]         = 100;
    ctx.x_hi[1]         = 100;
    ctx.sensor_seq      = 1u;

    sb_exec_grant_t g1 = sb_shield_step(&p, &st, &ctx, &prop_benign);
    assert(g1.discrete_granted && g1.reason == SB_OK);
    h_real += (double)g1.u_exec_q / (double)SB_SCALE_Q32 - d_true; /* ~0.06 */

    /* Tick 2: Attacker/faulty perception injects massive upward jump h_meas = h_alt = 10.0 */
    ctx.h_meas_q[0]     = q32_floor(10.0);
    ctx.h_meas_alt_q[0] = q32_floor(10.0);
    ctx.sensor_seq      = 2u;
    int64_t h_q_before  = st.h_q[0];
    sb_exec_grant_t g2  = sb_shield_step(&p, &st, &ctx, &prop_benign);
    assert(g2.reason == SB_ERR_INVALID_SENSOR && st.mode == SB_MODE_BACKUP);
    h_real += (double)g2.u_exec_q / (double)SB_SCALE_Q32 - d_true; /* 0.06 + 0.50 - 0.35 = 0.21 */

    /* BUG: Even though Tick 2 REJECTED the frame as SB_ERR_INVALID_SENSOR (impossible upward jump),
     * trust_meas=true overwrote st.h_q[0] from ~0.06 to ~10.15! */
    double latched_hq = (double)st.h_q[0] / (double)SB_SCALE_Q32;
    assert(latched_hq > 10.0);

    /* Ticks 3, 4, 5: Attacker keeps sending spoofed 10.0; upward-jump detector is now COMPLETELY BLINDED! */
    for (uint64_t seq = 3u; seq <= 5u; seq++) {
        ctx.sensor_seq = seq;
        sb_exec_grant_t gk = sb_shield_step(&p, &st, &ctx, &prop_benign);
        /* Not caught as SB_ERR_INVALID_SENSOR anymore — earns recovery credit in BACKUP! */
        assert(gk.reason == SB_ERR_IN_BACKUP);
        h_real += (double)gk.u_exec_q / (double)SB_SCALE_Q32 - d_true;
    }
    /* Shield has exited BACKUP into ACTIVE on hallucinated h=10.15 while real plant h_real is ~0.66! */
    assert(st.mode == SB_MODE_ACTIVE);

    /* Tick 6: Untrusted agent proposes aggressive negative actuation u_q = -1.00.
     * Spoofed h_meas = 10.0 is STILL accepted without upward-jump alarm, and CBF passes 10.0 - 1.0 - 0.38 >= 0! */
    sb_proposal_t prop_crash = prop_benign;
    prop_crash.u_q = q32_floor(-1.00);
    ctx.sensor_seq = 6u;
    sb_exec_grant_t g6 = sb_shield_step(&p, &st, &ctx, &prop_crash);
    assert(g6.discrete_granted && g6.reason == SB_OK && g6.u_exec_q == q32_floor(-1.00));
    h_real += (double)g6.u_exec_q / (double)SB_SCALE_Q32 - d_true; /* 0.66 - 1.00 - 0.35 = -0.69 < 0! */

    printf("[POC-1A CONFIRMED] Upward-jump spoof latched rejected h_meas=10.0 into st.h_q (%.2f -> %.2f), "
           "blinded upward-jump detector on ticks 3..6, exited BACKUP->ACTIVE, granted u=-1.00, "
           "and CRASHED real plant to h_real=%.4f < 0!\n",
           (double)h_q_before / (double)SB_SCALE_Q32, latched_hq, h_real);
    assert(h_real < -0.50);
}

/*
 * PoC 1B: Pre-Validation `last_sensor_seq` Mutation on Rejected Upward-Jump Frame
 * (`simplex_barrier_pcc.h:886` mutates `s->last_sensor_seq = ctx->sensor_seq` BEFORE line 889's
 * upward-jump check, permanently bricking the shield when a single rejected frame carries UINT64_MAX).
 */
static void poc_1b_rejected_jump_poisons_last_sensor_seq_forever(void) {
    const sb_tool_rule_t tools[] = {
        { .tool_id = 1u, .req_cap = 0x01ULL, .min_cost = 0u, .is_irreversible = false, .requires_path = true }
    };
    sb_policy_t p = make_policy(tools, 1u);
    sb_state_t st;
    sb_state_init(&st, q32_floor(0.80), 0x01ULL);

    sb_proposal_t prop;
    memset(&prop, 0, sizeof(prop));
    prop.tool_id        = 1u;
    prop.raw_path       = "/safe/ok.txt";
    prop.raw_path_len   = 12u;
    prop.u_q            = q32_floor(0.10);
    prop.farkas_lam0    = 1;
    prop.farkas_lam[0]  = 2;
    prop.farkas_lam[1]  = 3;
    prop.atten_cap_mask = 0x01ULL;
    prop.op             = SB_OP_COMMIT;

    sb_sensor_ctx_t ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.h_meas_q[0]     = q32_floor(0.80);
    ctx.h_meas_alt_q[0] = q32_floor(0.80);
    ctx.d_env_q[0]      = q32_ceil(0.05);
    ctx.d_actual_q[0]   = q32_ceil(0.02);
    ctx.x_hi[0]         = 100;
    ctx.x_hi[1]         = 100;
    ctx.sensor_seq      = 10u;

    assert(sb_shield_step(&p, &st, &ctx, &prop).discrete_granted);
    assert(st.last_sensor_seq == 10u);

    /* Contrast 1: Static sensor error (skew) with sensor_seq = UINT64_MAX does NOT poison last_sensor_seq */
    sb_sensor_ctx_t bad_skew = ctx;
    bad_skew.sensor_seq      = UINT64_MAX;
    bad_skew.h_meas_alt_q[0] = q32_floor(0.80) + p.max_sensor_skew_q + 10;
    assert(sb_shield_step(&p, &st, &bad_skew, &prop).reason == SB_ERR_INVALID_SENSOR);
    assert(st.last_sensor_seq == 10u); /* Properly preserved! */

    /* Recover back to ACTIVE on seq 11, 12, 13 */
    for (uint64_t q = 11u; q <= 13u; q++) {
        ctx.sensor_seq = q;
        (void)sb_shield_step(&p, &st, &ctx, &prop);
    }
    assert(st.mode == SB_MODE_ACTIVE && st.last_sensor_seq == 13u);

    /* Contrast 2 (BUG): Single REJECTED upward-jump frame with sensor_seq = UINT64_MAX */
    sb_sensor_ctx_t bad_jump = ctx;
    bad_jump.sensor_seq      = UINT64_MAX;
    bad_jump.h_meas_q[0]     = q32_floor(50.0);
    bad_jump.h_meas_alt_q[0] = q32_floor(50.0);
    sb_exec_grant_t gj = sb_shield_step(&p, &st, &bad_jump, &prop);
    assert(gj.reason == SB_ERR_INVALID_SENSOR);
    /* BUG: Even though the frame was REJECTED as SB_ERR_INVALID_SENSOR, last_sensor_seq is now UINT64_MAX! */
    assert(st.last_sensor_seq == UINT64_MAX);

    /* Every subsequent honest frame (seq = 14..30, and even UINT64_MAX itself!) is permanently rejected as replay! */
    for (uint64_t q = 14u; q <= 25u; q++) {
        ctx.sensor_seq = q;
        sb_exec_grant_t gr = sb_shield_step(&p, &st, &ctx, &prop);
        assert(!gr.discrete_granted && gr.reason == SB_ERR_INVALID_SENSOR && st.mode == SB_MODE_BACKUP);
    }
    ctx.sensor_seq = UINT64_MAX;
    assert(sb_shield_step(&p, &st, &ctx, &prop).reason == SB_ERR_INVALID_SENSOR);

    printf("[POC-1B CONFIRMED] Single rejected upward-jump frame poisoned last_sensor_seq=UINT64_MAX "
           "and permanently bricked all subsequent honest frames (including UINT64_MAX)!\n");
}

/*
 * PoC 2: `sb_concurrent_shield_t` (`sb_exec_shim.h`) Multi-Threaded `sensor_seq` Race
 * Causes Legitimate Concurrent Callers to Trigger False `SB_ERR_INVALID_SENSOR` Replay Lockdown
 * and Wipe Other Threads' Active Staged Leases!
 */
static void poc_2_concurrent_wrapper_seq_inversion_self_dos(void) {
    const sb_tool_rule_t tools[] = {
        { .tool_id = 1u, .req_cap = 0x01ULL, .min_cost = 0u,  .is_irreversible = false, .requires_path = true },
        { .tool_id = 2u, .req_cap = 0x02ULL, .min_cost = 50u, .is_irreversible = true,  .requires_path = true }
    };
    sb_policy_t p = make_policy(tools, 2u);
    sb_state_t init_st;
    sb_state_init(&init_st, q32_floor(1.0), 0x03ULL);

    sb_concurrent_shield_t cs;
    assert(sb_concurrent_init(&cs, &p, &init_st) == 0);

    sb_sensor_ctx_t ctx1;
    memset(&ctx1, 0, sizeof(ctx1));
    ctx1.h_meas_q[0] = q32_floor(1.0); ctx1.h_meas_alt_q[0] = q32_floor(1.0);
    ctx1.d_env_q[0]  = q32_ceil(0.05); ctx1.d_actual_q[0]   = q32_ceil(0.02);
    ctx1.x_hi[0]     = 100;            ctx1.x_hi[1]         = 100;
    ctx1.sensor_seq  = 1u;

    /* Thread A stages a valid lease in slot 0 at seq=1 */
    sb_proposal_t p_stage;
    memset(&p_stage, 0, sizeof(p_stage));
    p_stage.tool_id = 2u; p_stage.raw_path = "/safe/pay.db"; p_stage.raw_path_len = 12u;
    p_stage.u_q = q32_floor(0.10); p_stage.farkas_lam0 = 1; p_stage.farkas_lam[0] = 2; p_stage.farkas_lam[1] = 3;
    p_stage.atten_cap_mask = 0x03ULL; p_stage.extra_cost = 200u; p_stage.lease_id = 0u; p_stage.op = SB_OP_STAGE_LEASE;

    sb_exec_grant_t gs = sb_concurrent_step(&cs, &ctx1, &p_stage);
    assert(gs.discrete_granted);

    /* Now Thread A allocates seq=2 and Thread B allocates seq=3 outside cs.lock (the only API sb_concurrent_step offers).
     * Thread B acquires cs.lock first (seq=3), then Thread A acquires cs.lock (seq=2): */
    sb_proposal_t p_read = p_stage;
    p_read.tool_id = 1u; p_read.extra_cost = 0u; p_read.op = SB_OP_COMMIT;

    sb_sensor_ctx_t ctx_b = ctx1; ctx_b.sensor_seq = 3u;
    sb_sensor_ctx_t ctx_a = ctx1; ctx_a.sensor_seq = 2u;

    sb_exec_grant_t gb = sb_concurrent_step(&cs, &ctx_b, &p_read);
    assert(gb.discrete_granted);

    sb_exec_grant_t ga = sb_concurrent_step(&cs, &ctx_a, &p_read);
    sb_state_t snap;
    assert(sb_concurrent_snapshot(&cs, &snap));
    assert(!ga.discrete_granted && ga.reason == SB_ERR_INVALID_SENSOR && ga.leases_aborted);
    assert(snap.mode == SB_MODE_BACKUP && !snap.leases[0].active);

    sb_concurrent_destroy(&cs);
    printf("[POC-2 CONFIRMED] sb_concurrent_step has no locked seq assignment: normal thread scheduling "
           "inversion (seq=3 before seq=2) triggers false SB_ERR_INVALID_SENSOR, aborts all threads' "
           "active leases, and locks shared shield in SB_MODE_BACKUP!\n");
}

/*
 * PoC 3: Unchecked `audit_seq == UINT64_MAX` Wraparound Breaks `sb_audit_verify_chain`
 */
static void poc_3_audit_seq_u64_max_wrap_breaks_chain(void) {
    const sb_tool_rule_t tools[] = {
        { .tool_id = 1u, .req_cap = 0x01ULL, .min_cost = 0u, .is_irreversible = false, .requires_path = true }
    };
    sb_policy_t p = make_policy(tools, 1u);
    sb_state_t st;
    sb_state_init(&st, q32_floor(0.80), 0x01ULL);
    st.audit_seq = UINT64_MAX;

    uint64_t r = 0u; uint32_t a = 0u;
    assert(sb_state_valid(&p, &st, &r, &a)); /* accepted as valid! */

    sb_sensor_ctx_t ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.h_meas_q[0] = q32_floor(0.80); ctx.h_meas_alt_q[0] = q32_floor(0.80);
    ctx.d_env_q[0]  = q32_ceil(0.05);  ctx.d_actual_q[0]   = q32_ceil(0.02);
    ctx.x_hi[0]     = 100;             ctx.x_hi[1]         = 100;
    ctx.sensor_seq  = 1u;

    sb_proposal_t prop;
    memset(&prop, 0, sizeof(prop));
    prop.tool_id = 1u; prop.raw_path = "/safe/ok.txt"; prop.raw_path_len = 12u;
    prop.u_q = q32_floor(0.10); prop.farkas_lam0 = 1; prop.farkas_lam[0] = 2; prop.farkas_lam[1] = 3;
    prop.atten_cap_mask = 0x01ULL; prop.op = SB_OP_COMMIT;

    sb_exec_grant_t g = sb_shield_step(&p, &st, &ctx, &prop);
    assert(g.discrete_granted && st.audit_seq == 0u && st.audit_head_hash != 0u);
    assert(!sb_audit_verify_chain(&st)); /* broken chain immediately after granted step! */
    printf("[POC-3 CONFIRMED] audit_seq=UINT64_MAX passes sb_state_valid, wraps to 0 on grant, "
           "and breaks sb_audit_verify_chain()!\n");
}

/*
 * Edge-Case Torture: Canonicalizer 254/255/256 boundaries + FIFO O_NONBLOCK shim defense
 */
static void test_canon_and_shim_boundaries(void) {
    const sb_alias_entry_t aliases[] = {
        { "/safe/short", "/safe/very_long_expanded_target_directory_name_0123456789" }
    };
    char out[SB_MAX_PATH];
    char raw[300];

    /* Exact 255-char path (max allowed: len < 256) */
    memset(raw, 'a', sizeof(raw));
    memcpy(raw, "/safe/", 6u);
    raw[255] = '\0';
    assert(sb_galois_canonicalize(raw, 255u, aliases, 1u, "/safe/", false, out, sizeof(out)));
    assert(strlen(out) == 255u);

    /* Exact 256-char path rejected */
    raw[255] = 'a';
    raw[256] = '\0';
    assert(!sb_galois_canonicalize(raw, 256u, aliases, 1u, "/safe/", false, out, sizeof(out)));

    /* Alias expansion pushing 230-char path over 255 rejected cleanly without overflow */
    memset(raw, 'b', sizeof(raw));
    memcpy(raw, "/safe/short/", 12u);
    raw[230] = '\0';
    assert(!sb_galois_canonicalize(raw, 230u, aliases, 1u, "/safe/", false, out, sizeof(out)));

    /* Shim FIFO non-blocking rejection check (ensures FIFO in /safe/ cannot hang victim open!) */
    char root[] = "/tmp/carbon_v6_shim_XXXXXX";
    assert(mkdtemp(root) != NULL);
    int dirfd = open(root, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    assert(dirfd >= 0);
    char fifo_path[512];
    snprintf(fifo_path, sizeof(fifo_path), "%s/evil_fifo", root);
    assert(mkfifo(fifo_path, 0600) == 0);

    sb_exec_grant_t g;
    memset(&g, 0, sizeof(g));
    g.discrete_granted = true;
    memcpy(g.canon_path, "/safe/evil_fifo", 16u);
    int fd = sb_open_verified_beneath(dirfd, "/safe/", &g, O_RDONLY, 0);
    assert(fd < 0 && errno == EINVAL); /* did NOT hang on readerless FIFO, rejected S_ISFIFO! */

    /* 1-char filename /safe/a check */
    int reg = openat(dirfd, "a", O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0600);
    assert(reg >= 0);
    assert(write(reg, "ok", 2u) == 2);
    (void)close(reg);
    memcpy(g.canon_path, "/safe/a", 8u);
    fd = sb_open_verified_beneath(dirfd, "/safe/", &g, O_RDONLY, 0);
    assert(fd >= 0);
    int fl = fcntl(fd, F_GETFL, 0);
    assert(fl >= 0 && (fl & O_NONBLOCK) == 0); /* O_NONBLOCK properly stripped! */
    (void)close(fd);

    (void)unlinkat(dirfd, "evil_fifo", 0);
    (void)unlinkat(dirfd, "a", 0);
    (void)close(dirfd);
    (void)rmdir(root);
    printf("[EDGE-CHECK PASS] 255/256-byte canonicalizer & FIFO O_NONBLOCK shim checks passed.\n");
}

int main(void) {
    poc_1a_upward_jump_spoof_latches_and_crashes_plant();
    poc_1b_rejected_jump_poisons_last_sensor_seq_forever();
    poc_2_concurrent_wrapper_seq_inversion_self_dos();
    poc_3_audit_seq_u64_max_wrap_breaks_chain();
    test_canon_and_shim_boundaries();
    return 0;
}
