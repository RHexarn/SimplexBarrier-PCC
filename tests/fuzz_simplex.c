/*
 * SimplexBarrier-PCC v3 — Hardened Clang libFuzzer Harness (ASan + UBSan)
 * =======================================================================
 * Fuzzes full path lengths 1..255 + stateful multi-step slot-indexed lease trajectories
 * asserting ALL v3 hard invariants on EVERY step:
 *   0 <= h_q <= 2^60
 *   blast_used + sumReserved(leases) <= blast_cap
 *   countActive(leases) <= max_staged_leases
 *   (cap_mask & init_cap) == cap_mask
 */

#include <assert.h>
#include <stdint.h>
#include <stddef.h>
#include <string.h>

#include "simplex_barrier_pcc.h"

static int64_t read_i64_dom(const uint8_t *p) {
    int64_t v = 0;
    for (int i = 0; i < 8; i++) v |= ((int64_t)p[i]) << (8 * i);
    if ((p[0] & 0x3Fu) == 0u) return v;
    int64_t mag = v & (SB_DOMAIN_LIMIT_Q32 - 1);
    return (v < 0) ? -mag : mag;
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    if (size < 8u) return 0;

    const sb_alias_entry_t aliases[] = {
        { "/safe/link1",    "/etc/shadow" },
        { "/safe/ssl_link", "/etc/ssl" },
        { "/safe/a",        "/safe/b" },
        { "/safe/a/secret", "/etc/passwd" },
        { "/safe/cyc1",     "/safe/cyc2" },
        { "/safe/cyc2",     "/safe/cyc1" },
        { "/safe/good",     "/safe/sub/ok" }
    };
    const size_t n_aliases = sizeof(aliases) / sizeof(aliases[0]);
    bool ci = (data[0] & 1u) != 0u;
    size_t plen = size - 1u;
    if (plen >= SB_MAX_PATH) plen = SB_MAX_PATH - 1u;

    char out[SB_MAX_PATH];
    out[0] = 'Z';
    bool ok = sb_galois_canonicalize((const char *)(data + 1u), plen, aliases, n_aliases, "/safe/", ci, out, sizeof(out));
    if (ok) {
        size_t olen = strlen(out);
        assert(olen > 6u && memcmp(out, "/safe/", 6u) == 0);
        assert(strstr(out, "/../") == NULL);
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
        { .tool_id = 1u, .req_cap = 0x01ULL, .min_cost = 0u,  .is_irreversible = false, .requires_path = true },
        { .tool_id = 2u, .req_cap = 0x02ULL, .min_cost = 50u, .is_irreversible = true,  .requires_path = false }
    };
    sb_policy_t pol = {
        .alpha_lo_q        = SB_SCALE_Q32 / 4,
        .d_max_q           = SB_SCALE_Q32 / 2,
        .u_backup_q        = ((data[0] & 2u) != 0u) ? SB_DOMAIN_LIMIT_Q32 : SB_SCALE_Q32,
        .h_backup_q        = SB_SCALE_Q32 / 2,
        .a1                = 2,
        .a2                = 3,
        .b_safe            = 1000,
        .blast_cap         = 5000u,
        .max_staged_leases = 4u,
        .dwell_max         = 3u,
        .tools             = tools,
        .n_tools           = 2u,
        .aliases           = aliases,
        .n_aliases         = n_aliases,
        .allowed_prefix    = "/safe/",
        .case_insensitive  = ci
    };
    const uint64_t init_cap = 0x000FULL;
    sb_state_t st;
    sb_state_init(&st, ((data[0] & 4u) != 0u) ? (SB_DOMAIN_LIMIT_Q32 - 1000) : SB_SCALE_Q32, init_cap);

    size_t pos = 1u;
    while (pos + 32u <= size) {
        int64_t u_q   = read_i64_dom(data + pos);
        int64_t d_env = (int64_t)((uint64_t)data[pos + 8u] * (uint64_t)pol.d_max_q / 255ULL);
        int64_t d_act = ((data[pos + 9u] & 1u) != 0u)
                            ? -((int64_t)data[pos + 10u] * SB_SCALE_Q32)
                            : (int64_t)((uint64_t)data[pos + 10u] * (uint64_t)d_env / 255ULL);
        sb_sensor_ctx_t ctx = {
            .d_env_q        = d_env,
            .d_actual_q     = d_act,
            .x1_hi          = (int64_t)data[pos + 11u] * 2,
            .x2_hi          = (int64_t)data[pos + 12u] * 2,
            .e_process_trig = (data[pos + 13u] & 1u) != 0u,
            .soft_stage     = (data[pos + 13u] & 2u) != 0u
        };
        sb_proposal_t prop = {
            .tool_id        = (uint32_t)(data[pos + 14u] % 4u),
            .raw_path       = "/safe/ok.json",
            .raw_path_len   = 13u,
            .u_q            = u_q,
            .farkas_lam0    = (int64_t)(int8_t)data[pos + 15u],
            .farkas_lam1    = (int64_t)data[pos + 16u],
            .farkas_lam2    = (int64_t)data[pos + 17u],
            .atten_cap_mask = (uint64_t)(data[pos + 18u] & 0x1Fu),
            .extra_cost     = (uint64_t)data[pos + 19u] * 10u,
            .lease_id       = (uint32_t)(data[pos + 21u] % 6u),
            .op             = (sb_action_op_t)(data[pos + 20u] % 5u)
        };
        (void)sb_shield_step(&pol, &st, &ctx, &prop);

        uint64_t rsum = 0u; uint32_t rcnt = 0u;
        assert(sb_sum_leases_checked(&pol, &st, &rsum, &rcnt));
        assert(st.h_q >= 0 && st.h_q <= SB_DOMAIN_LIMIT_Q32);
        assert(st.blast_used <= pol.blast_cap && rsum <= (pol.blast_cap - st.blast_used));
        assert(rcnt <= pol.max_staged_leases);
        assert((st.cap_mask & init_cap) == st.cap_mask);
        pos += 32u;
    }
    return 0;
}
