/*
 * SimplexBarrier-PCC v6 — Hardened Clang libFuzzer Harness (ASan + UBSan)
 * =======================================================================
 * Fuzzes:
 *   - Canonicalizer: full path lengths 1..255; v6 fast path MUST equal the verbatim v5 reference
 *     bit-for-bit, plus prefix / no-`..` / no-`%` / alias-fixed-point safety assertions.
 *   - Stateful multi-step trajectories over n_cbfs in [1,4], n_dims in [1,8], with replayed / reordered
 *     sensor frames, dual-estimator skew, spoofed upward jumps, out-of-envelope disturbances, corrupt
 *     mode / clean_streak / h_q, per-tool caps, tumbling-window rate limits, capability expiry and
 *     revocation. Invariants checked after EVERY step:
 *       * any static-sensor / state / replay / jump failure => fail-safe BACKUP (u_backup, no grant)
 *       * non-starvation: healthy env + valid sensor => untrusted proposals never latch BACKUP
 *       * u_exec in [u_min, u_max]; sb_state_valid (global + per-tool budget conservation)
 *       * capability monotonicity; last_sensor_seq monotone; audit_seq += 1; audit chain verifies
 */

#include <assert.h>
#include <stdint.h>
#include <stddef.h>
#include <string.h>

#include "simplex_barrier_pcc.h"

/* Verbatim v5 reference canonicalizer (re-parse after every alias hop). */
static bool ref5_canonicalize(const char *raw_path, size_t raw_len, const sb_alias_entry_t *aliases,
                              size_t n_aliases, const char *allowed_prefix, bool ci,
                              char *out_canon, size_t out_cap) {
    if (!out_canon || out_cap < SB_MAX_PATH) return false;
    out_canon[0] = '\0';
    if (!raw_path || !allowed_prefix) return false;
    if (raw_len == 0u || raw_len >= SB_MAX_PATH) return false;
    if (!sb_is_canonical_config_path(allowed_prefix, true)) return false;
    if (!sb_aliases_valid(aliases, n_aliases, ci)) return false;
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
        size_t best_idx = n_aliases, best_len = 0u, clen = strlen(buf_a);
        for (size_t a = 0u; a < n_aliases; a++) {
            size_t alen = strlen(aliases[a].alias);
            if (clen >= alen && alen > best_len && sb_str_eq_ci(buf_a, aliases[a].alias, alen, ci) &&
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
    size_t plen = strlen(pref_norm), clen = strlen(buf_a);
    if (clen <= plen) return false;
    if (!sb_str_eq_ci(buf_a, pref_norm, plen, ci) || buf_a[plen] != '/') return false;
    memcpy(buf_a, pref_norm, plen);
    memcpy(out_canon, buf_a, clen + 1u);
    return true;
}

static int64_t read_i64_dom(const uint8_t *p) {
    uint64_t uv = 0u;
    for (unsigned i = 0u; i < 8u; i++) uv |= ((uint64_t)p[i]) << (8u * i);
    int64_t v;
    memcpy(&v, &uv, sizeof(v));
    if ((p[0] & 0x3Fu) == 0u) return v;
    uint64_t mag = uv & ((uint64_t)SB_DOMAIN_LIMIT_Q32 - 1ULL);
    return ((uv >> 63) != 0u) ? -(int64_t)mag : (int64_t)mag;
}

#define CHUNK 40u

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    if (size < 8u) return 0;

    const sb_alias_entry_t aliases[] = {
        { "/safe/link1",    "/etc/shadow" }, { "/safe/ssl_link", "/etc/ssl" },
        { "/safe/a",        "/safe/b" },     { "/safe/a/secret", "/etc/passwd" },
        { "/safe/cyc1",     "/safe/cyc2" },  { "/safe/cyc2",     "/safe/cyc1" },
        { "/safe/good",     "/safe/sub/ok" },
        { "/safe/h0", "/safe/h1" }, { "/safe/h1", "/safe/h2" }, { "/safe/h2", "/safe/h3" },
        { "/safe/h3", "/safe/h4" }, { "/safe/h4", "/safe/h5" }, { "/safe/h5", "/safe/h6" },
        { "/safe/h6", "/safe/h7" }, { "/safe/h7", "/safe/final" }
    };
    const size_t n_aliases = sizeof(aliases) / sizeof(aliases[0]);
    bool ci = (data[0] & 1u) != 0u;
    size_t plen = size - 1u;
    if (plen >= SB_MAX_PATH) plen = SB_MAX_PATH - 1u;

    char out[SB_MAX_PATH], out_ref[SB_MAX_PATH];
    out[0] = 'Z';
    bool ok = sb_galois_canonicalize((const char *)(data + 1u), plen, aliases, n_aliases, "/safe/", ci, out, sizeof(out));
    bool ok_ref = ref5_canonicalize((const char *)(data + 1u), plen, aliases, n_aliases, "/safe/", ci, out_ref, sizeof(out_ref));
    assert(ok == ok_ref && strcmp(out, out_ref) == 0); /* v6 fast path == v5 reference, bit-for-bit */
    if (ok) {
        size_t olen = strlen(out);
        assert(olen > 6u && memcmp(out, "/safe/", 6u) == 0);
        assert(strstr(out, "/../") == NULL && strstr(out, "/./") == NULL && strstr(out, "//") == NULL);
        assert(!(olen >= 3u && memcmp(out + olen - 3u, "/..", 3u) == 0));
        assert(strchr(out, '%') == NULL && strchr(out, '\\') == NULL && strchr(out, ':') == NULL);
        assert(strchr(out, ';') == NULL && strchr(out, '?') == NULL && strchr(out, '#') == NULL);
        for (size_t a = 0u; a < n_aliases; a++) {
            size_t alen = strlen(aliases[a].alias);
            assert(!(olen >= alen && sb_str_eq_ci(out, aliases[a].alias, alen, ci) &&
                     (out[alen] == '\0' || out[alen] == '/')));
        }
    } else {
        assert(out[0] == '\0');
    }

    const sb_tool_rule_t tools[] = {
        { .tool_id = 1u, .req_cap = 0x01ULL, .min_cost = 0u,  .is_irreversible = false, .requires_path = true,
          .max_calls_per_window = 3u, .window_ticks = 4u },
        { .tool_id = 2u, .req_cap = 0x02ULL, .min_cost = 50u, .is_irreversible = true,  .requires_path = true,
          .tool_cap = 2000u },
        { .tool_id = 3u, .req_cap = 0x04ULL, .min_cost = 20u, .is_irreversible = true,  .requires_path = false,
          .tool_cap = 500u, .max_calls_per_window = 2u, .window_ticks = 7u }
    };
    int64_t u_bk  = ((data[0] & 2u) != 0u) ? SB_DOMAIN_LIMIT_Q32 : SB_SCALE_Q32;
    int64_t d_max = SB_SCALE_Q32 / 2;
    sb_policy_t pol;
    memset(&pol, 0, sizeof(pol));
    pol.n_cbfs = 1u + (uint32_t)((data[0] >> 4) & 3u);
    pol.n_dims = 1u + (uint32_t)(data[1] & 7u);
    for (uint32_t k = 0u; k < SB_MAX_CBFS; k++) {
        pol.alpha_lo_q[k] = SB_SCALE_Q32 / (int64_t)(4u + k);
        pol.d_max_q[k]    = d_max - (int64_t)k * (SB_SCALE_Q32 / 16);
        pol.d_jump_q[k]   = ((data[0] & 8u) != 0u) ? pol.d_max_q[k] : 0;
        pol.h_backup_q[k] = SB_SCALE_Q32 / 2 - (int64_t)k * (SB_SCALE_Q32 / 32);
    }
    for (uint32_t j = 0u; j < SB_MAX_DIM; j++) pol.a[j] = (int64_t)((j * 7u + 2u) % 5u);
    pol.u_min_q           = -SB_SCALE_Q32;
    pol.u_max_q           = (u_bk > 2 * SB_SCALE_Q32) ? u_bk : (2 * SB_SCALE_Q32);
    pol.u_backup_q        = u_bk;
    pol.b_safe            = 1000;
    pol.max_sensor_skew_q = SB_SCALE_Q32 / 8;
    pol.max_h_jump_q      = ((data[1] & 8u) != 0u) ? SB_DOMAIN_LIMIT_Q32 : SB_SCALE_Q32 / 4;
    pol.blast_cap         = 5000u;
    pol.max_staged_leases = 4u;
    pol.dwell_max         = 3u;
    pol.tools             = tools;
    pol.n_tools           = 3u;
    pol.aliases           = aliases;
    pol.n_aliases         = n_aliases;
    pol.allowed_prefix    = "/safe/";
    pol.case_insensitive  = ci;
    assert(sb_policy_valid(&pol));

    const uint64_t init_cap = 0x000FULL;
    static sb_state_t st;
    sb_state_init(&st, ((data[0] & 4u) != 0u) ? (SB_DOMAIN_LIMIT_Q32 - 1000) : SB_SCALE_Q32, init_cap);
    if ((data[1] & 0x30u) == 0x30u) st.cap_expires_seq = 5u + (uint64_t)(data[2] & 15u);

    const char *path_choices[8] = {
        "/safe/a.txt", "/safe/A.TXT", "/safe/other.db", "/SAFE/ok.json",
        "/safe/h0/x.json", "/safe/%2561.txt", "/safe/link1/z", "/safe/./q//r.txt"
    };

    uint64_t seq = 0u;
    size_t pos = 2u;
    while (pos + CHUNK <= size) {
        const uint8_t *c = data + pos;
        int64_t u_q = ((c[22] & 7u) == 0u) ? SB_DOMAIN_LIMIT_Q32 : read_i64_dom(c);

        /* Occasional trusted-supervisor revocation */
        if ((c[39] & 31u) == 0u) {
            uint64_t before = st.cap_mask, aseq = st.audit_seq;
            (void)sb_revoke_caps(&st, (uint64_t)(c[38] & 0x0Fu));
            assert((st.cap_mask & before) == st.cap_mask && st.audit_seq == aseq + 1u);
            for (uint32_t i = 0u; i < SB_MAX_LEASES; i++) assert(!st.leases[i].active);
        }

        sb_sensor_ctx_t ctx;
        memset(&ctx, 0, sizeof(ctx));
        for (uint32_t k = 0u; k < SB_MAX_CBFS; k++) {
            int64_t dmk = pol.d_max_q[k];
            int64_t d_env = (int64_t)((uint64_t)c[8] * (uint64_t)dmk / 255ULL);
            int64_t d_act;
            uint8_t d_sel = (uint8_t)((c[9] >> (2u * k)) & 3u);
            if (d_sel == 0u)      d_act = (int64_t)((uint64_t)c[10] * (uint64_t)d_env / 255ULL);
            else if (d_sel == 1u) d_act = -((int64_t)c[10] * SB_SCALE_Q32);
            else if (d_sel == 2u) d_act = ((c[10] & 7u) == 0u) ? d_env + 1 : d_env / 2;
            else                  d_act = ((c[10] & 15u) == 0u) ? dmk + (int64_t)c[10] * SB_SCALE_Q32 + 1 : 0;
            int64_t hq = (st.h_q[k] >= 0) ? st.h_q[k] : 0;
            int64_t h_meas = hq + ((int64_t)(int8_t)c[24 + k] * (SB_SCALE_Q32 / 64));
            if ((c[23] & 7u) == 0u && k == 0u) h_meas = -((int64_t)c[28] + 1);
            if ((c[23] & 7u) == 1u) h_meas = hq + pol.u_max_q + pol.max_h_jump_q + (int64_t)(c[28] & 1u); /* spoof jump */
            if (h_meas > SB_DOMAIN_LIMIT_Q32) h_meas = SB_DOMAIN_LIMIT_Q32;
            int64_t alt = h_meas + ((int64_t)(int8_t)c[34] * (SB_SCALE_Q32 / 512));
            if (alt < 0) alt = 0;
            if ((c[35] & 15u) == 0u) alt = h_meas + pol.max_sensor_skew_q + 1; /* skew attack */
            ctx.h_meas_q[k] = h_meas; ctx.h_meas_alt_q[k] = alt;
            ctx.d_env_q[k] = d_env; ctx.d_actual_q[k] = d_act;
        }
        for (uint32_t j = 0u; j < SB_MAX_DIM; j++) ctx.x_hi[j] = (int64_t)((c[11] >> (j & 7u)) & 7u) * 2;
        ctx.e_process_trig = (c[13] & 1u) != 0u;
        ctx.soft_stage     = (c[13] & 2u) != 0u;
        if ((c[36] & 7u) == 0u && seq > 0u) ctx.sensor_seq = seq - (uint64_t)(c[36] >> 7); /* replay / reorder */
        else ctx.sensor_seq = seq + 1u + (uint64_t)(c[36] & 3u);
        if (ctx.sensor_seq > seq) seq = ctx.sensor_seq;

        if ((c[25] & 15u) == 0u) st.mode = (sb_mode_t)c[26];
        if ((c[27] & 15u) == 0u) st.h_q[c[28] & 3u] = -((int64_t)c[28] + 1);
        if ((c[30] & 15u) == 0u) st.clean_streak = (uint32_t)c[31];

        const char *chosen_path = path_choices[c[29] & 7u];
        sb_proposal_t prop;
        memset(&prop, 0, sizeof(prop));
        prop.tool_id        = (uint32_t)(c[14] % 4u);
        prop.raw_path       = chosen_path;
        prop.raw_path_len   = strlen(chosen_path);
        prop.u_q            = u_q;
        prop.farkas_lam0    = (int64_t)(int8_t)c[15];
        for (uint32_t j = 0u; j < SB_MAX_DIM; j++) {
            prop.farkas_lam[j] = prop.farkas_lam0 * pol.a[j] + (int64_t)((c[16] >> (j & 7u)) & 1u) - (int64_t)((c[37] >> (j & 7u)) & 1u);
        }
        prop.atten_cap_mask = (uint64_t)(c[18] & 0x1Fu);
        prop.extra_cost     = (uint64_t)c[19] * 10u;
        prop.lease_id       = (uint32_t)(c[21] % 6u);
        prop.op             = (sb_action_op_t)(c[20] % 5u);

        bool sensor_was_bad = !sb_sensor_valid(&pol, &ctx);
        uint64_t pre_r = 0u; uint32_t pre_c = 0u;
        bool state_was_bad = !sb_state_valid(&pol, &st, &pre_r, &pre_c);
        bool dyn_bad = false;
        if (!sensor_was_bad && !state_was_bad && st.has_stepped) {
            if (ctx.sensor_seq <= st.last_sensor_seq) dyn_bad = true;
            for (uint32_t k = 0u; k < pol.n_cbfs; k++) {
                if (ctx.h_meas_q[k] > st.h_q[k] + pol.u_max_q + pol.max_h_jump_q) dyn_bad = true;
            }
        }
        sb_mode_t pre_mode   = st.mode;
        uint64_t  pre_cap    = st.cap_mask;
        uint64_t  pre_last   = st.last_sensor_seq;
        uint64_t  pre_aseq   = st.audit_seq;
        bool      pre_hs     = st.has_stepped;
        int64_t   pre_h[SB_MAX_CBFS];
        memcpy(pre_h, st.h_q, sizeof(pre_h));

        const sb_proposal_t *prop_ptr = ((c[38] & 31u) == 0u) ? NULL : &prop;
        sb_exec_grant_t g = sb_shield_step(&pol, &st, &ctx, prop_ptr);

        if (sensor_was_bad || state_was_bad || dyn_bad) {
            assert(!g.discrete_granted && g.continuous_used_backup && g.u_exec_q == pol.u_backup_q);
            assert(st.mode == SB_MODE_BACKUP && st.clean_streak == 0u);
            for (uint32_t i = 0u; i < SB_MAX_LEASES; i++) assert(!st.leases[i].active);
            /* V6-H3/H4 + Opus F1: EVERY failsafe step is monotone non-increasing in h_q! */
            for (uint32_t k = 0u; k < pol.n_cbfs; k++) {
                assert(st.h_q[k] <= sb_clamp_domain(pre_h[k]));
            }
            /* V6-H1/H2/F1c: ANY invalid sensor frame (static OR replay OR upward-jump) leaves
             * trusted h_q (clamped) and last_sensor_seq completely untouched! */
            if (sensor_was_bad || (!state_was_bad && dyn_bad)) {
                assert(st.last_sensor_seq == pre_last);
                for (uint32_t k = 0u; k < pol.n_cbfs; k++) assert(st.h_q[k] == sb_clamp_domain(pre_h[k]));
            }
        } else if (pre_mode != SB_MODE_BACKUP && !ctx.e_process_trig) {
            assert(st.mode != SB_MODE_BACKUP); /* anti-starvation (even on prop_ptr == NULL!) */
            if (!prop_ptr) assert(!g.discrete_granted && g.reason == SB_ERR_DOMAIN && g.u_exec_q == pol.u_backup_q);
        }
        if (g.discrete_granted) {
            assert(!sensor_was_bad && !state_was_bad && !dyn_bad && g.reason == SB_OK);
            assert(st.cap_expires_seq == 0u || ctx.sensor_seq <= st.cap_expires_seq);
        }
        assert(g.u_exec_q >= pol.u_min_q && g.u_exec_q <= pol.u_max_q);

        uint64_t rsum = 0u; uint32_t rcnt = 0u;
        assert(sb_state_valid(&pol, &st, &rsum, &rcnt));
        assert((st.cap_mask & init_cap) == st.cap_mask && (st.cap_mask & pre_cap) == st.cap_mask);
        if (pre_hs) assert(st.last_sensor_seq >= pre_last);
        assert(st.audit_seq == pre_aseq + 1u);
        assert(sb_audit_verify_chain(&st));
        pos += CHUNK;
    }
    return 0;
}
