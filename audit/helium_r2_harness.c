/*
 * Read-only Round-2 C99 differential oracle harness for SimplexBarrier-PCC v2.
 * Supports:
 *   G <raw_hex> <prefix_hex> <ci_0_1> <n_aliases> [<alias_hex|NULL> <target_hex|NULL> ...]
 *   S <h_q> <cap_mask> <blast_used> <blast_resv> <leases> <mode> <streak>
 *     <d_env> <d_act> <x1> <x2> <etrig> <soft>
 *     <tool_id> <raw_hex> <u_q> <lam0> <lam1> <lam2> <atten> <extra_cost> <op>
 */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "simplex_barrier_pcc.h"

static int hex_nib(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static size_t dec_hex(const char *h, char *out, size_t max_out) {
    if (strcmp(h, "-") == 0) { out[0] = '\0'; return 0u; }
    size_t hlen = strlen(h);
    if ((hlen & 1u) != 0u) return (size_t)-1;
    size_t blen = hlen / 2u;
    if (blen >= max_out) return (size_t)-1;
    for (size_t i = 0u; i < blen; i++) {
        int hi = hex_nib(h[2u * i]);
        int lo = hex_nib(h[2u * i + 1u]);
        if (hi < 0 || lo < 0) return (size_t)-1;
        out[i] = (char)((hi << 4) | lo);
    }
    out[blen] = '\0';
    return blen;
}

static void pr_hex(const char *s, size_t len) {
    if (len == 0u) { putchar('-'); return; }
    for (size_t i = 0u; i < len; i++) printf("%02x", (unsigned char)s[i]);
}

#define MAX_AL 16u
#define MAX_TK 2048u

int main(void) {
    char cmd[16];
    char raw[1024], pref[1024];
    char abufs[MAX_AL][1024], tbufs[MAX_AL][1024];
    sb_alias_entry_t al[MAX_AL];

    const sb_tool_rule_t tools[] = {
        { .tool_id = 1u, .req_cap = 0x01ULL, .min_cost = 10u, .is_irreversible = false, .requires_path = true },
        { .tool_id = 2u, .req_cap = 0x02ULL, .min_cost = 50u, .is_irreversible = true,  .requires_path = true },
        { .tool_id = 3u, .req_cap = 0x04ULL, .min_cost = 1u,  .is_irreversible = true,  .requires_path = false }
    };
    const sb_alias_entry_t step_al[] = {
        { "/safe/tmp_link", "/safe/../prod/db" },
        { "/safe/ssl_link", "/etc/ssl" },
        { "/safe/a",        "/safe/b" },
        { "/safe/a/secret", "/etc/passwd" },
        { "/safe/ok_link",  "/safe/reports/q4.json" }
    };
    sb_policy_t pol = {
        .alpha_lo_q = SB_SCALE_Q32 / 4,
        .d_max_q = (int64_t)((uint64_t)SB_SCALE_Q32 / 2ULL),
        .u_backup_q = SB_SCALE_Q32,
        .h_backup_q = SB_SCALE_Q32 / 2,
        .a1 = 2, .a2 = 3, .b_safe = 1000,
        .blast_cap = 1000u, .max_staged_leases = 4u, .dwell_max = 3u,
        .tools = tools, .n_tools = 3u, .aliases = step_al, .n_aliases = 5u,
        .allowed_prefix = "/safe/", .case_insensitive = true
    };

    while (scanf("%15s", cmd) == 1) {
        if (strcmp(cmd, "G") == 0) {
            char rhex[MAX_TK], phex[MAX_TK];
            int ci_i = 0;
            size_t nal = 0u;
            if (scanf("%2047s %2047s %d %zu", rhex, phex, &ci_i, &nal) != 4) break;
            size_t rlen = dec_hex(rhex, raw, sizeof(raw));
            (void)dec_hex(phex, pref, sizeof(pref));
            if (nal > MAX_AL) nal = MAX_AL;
            for (size_t i = 0u; i < nal; i++) {
                char ah[MAX_TK], th[MAX_TK];
                if (scanf("%2047s %2047s", ah, th) != 2) return 2;
                if (strcmp(ah, "NULL") == 0) al[i].alias = NULL;
                else { (void)dec_hex(ah, abufs[i], sizeof(abufs[i])); al[i].alias = abufs[i]; }
                if (strcmp(th, "NULL") == 0) al[i].target = NULL;
                else { (void)dec_hex(th, tbufs[i], sizeof(tbufs[i])); al[i].target = tbufs[i]; }
            }
            char out[SB_MAX_PATH];
            memset(out, 0x5A, sizeof(out));
            bool ok = sb_galois_canonicalize(raw, rlen, al, nal, pref, ci_i != 0, out, sizeof(out));
            printf("%d %d ", ok ? 1 : 0, out[0] == '\0' ? 1 : 0);
            pr_hex(out, strlen(out));
            putchar('\n');
            fflush(stdout);
        } else if (strcmp(cmd, "S") == 0) {
            sb_state_t s;
            sb_sensor_ctx_t ctx;
            sb_proposal_t prop;
            int mode_i, etrig_i, soft_i, op_i;
            char rhex[MAX_TK];
            if (scanf(
                "%" SCNd64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu32 " %d %" SCNu32 " "
                "%" SCNd64 " %" SCNd64 " %" SCNd64 " %" SCNd64 " %d %d "
                "%" SCNu32 " %2047s %" SCNd64 " %" SCNd64 " %" SCNd64 " %" SCNd64 " %" SCNu64 " %" SCNu64 " %d",
                &s.h_q, &s.cap_mask, &s.blast_used, &s.blast_reserved, &s.active_leases, &mode_i, &s.clean_streak,
                &ctx.d_env_q, &ctx.d_actual_q, &ctx.x1_hi_q, &ctx.x2_hi_q, &etrig_i, &soft_i,
                &prop.tool_id, rhex, &prop.u_q, &prop.farkas_lam0, &prop.farkas_lam1, &prop.farkas_lam2,
                &prop.atten_cap_mask, &prop.extra_cost, &op_i
            ) != 22) break;
            size_t rlen = dec_hex(rhex, raw, sizeof(raw));
            s.mode = (sb_mode_t)mode_i;
            ctx.e_process_trig = (etrig_i != 0);
            ctx.soft_stage = (soft_i != 0);
            prop.raw_path = raw;
            prop.raw_path_len = rlen;
            prop.op = (sb_action_op_t)op_i;
            sb_exec_grant_t g = sb_shield_step(&pol, &s, &ctx, &prop);
            printf("%d %d %d %" PRId64 " %" PRIu64 " %" PRId64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu32 " %d %" PRIu32 " ",
                   g.discrete_granted ? 1 : 0, g.continuous_used_backup ? 1 : 0, (int)g.reason, g.u_exec_q,
                   g.eff_cost, s.h_q, s.cap_mask, s.blast_used, s.blast_reserved, s.active_leases,
                   (int)s.mode, s.clean_streak);
            pr_hex(g.canon_path, strlen(g.canon_path));
            putchar('\n');
            fflush(stdout);
        } else if (strcmp(cmd, "G_NULL") == 0) {
            char rhex[MAX_TK], phex[MAX_TK];
            size_t nal = 0u;
            if (scanf("%2047s %2047s %zu", rhex, phex, &nal) != 3) break;
            size_t rlen = dec_hex(rhex, raw, sizeof(raw));
            (void)dec_hex(phex, pref, sizeof(pref));
            char out[SB_MAX_PATH];
            out[0] = 'Z';
            bool ok = sb_galois_canonicalize(raw, rlen, NULL, nal, pref, true, out, sizeof(out));
            printf("%d %d\n", ok ? 1 : 0, out[0] == '\0' ? 1 : 0);
            fflush(stdout);
        } else {
            break;
        }
    }
    return 0;
}
