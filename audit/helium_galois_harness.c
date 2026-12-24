/*
 * Read-only C99 test harness for SimplexBarrier-PCC Galois canonicalizer audit.
 * Reads tab-separated or length-prefixed test cases from stdin and emits exact
 * C99 results (return bool, initialized/changed flag, output string hex) so
 * Python can run Hypothesis differential testing against simplex_barrier_pcc.py.
 *
 * Line protocol (hex-encoded fields to preserve arbitrary bytes incl. NUL/non-ASCII):
 *   <raw_hex> <allowed_prefix_hex> <n_aliases> [<alias_hex> <target_hex> ...]
 * Or special command:
 *   NULL_ALIASES <raw_hex> <allowed_prefix_hex> <claimed_n_aliases>
 *   OUT_CAP <raw_hex> <allowed_prefix_hex> <out_cap>
 * Output line:
 *   <ok_0_or_1> <out_modified_0_or_1> <out_hex>
 */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "simplex_barrier_pcc.h"

static int hex_nibble(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static size_t decode_hex(const char *hex, char *out, size_t max_out) {
    if (strcmp(hex, "-") == 0) {
        out[0] = '\0';
        return 0u;
    }
    size_t hlen = strlen(hex);
    if ((hlen & 1u) != 0u) return (size_t)-1;
    size_t blen = hlen / 2u;
    if (blen >= max_out) return (size_t)-1;
    for (size_t i = 0u; i < blen; i++) {
        int hi = hex_nibble(hex[2u * i]);
        int lo = hex_nibble(hex[2u * i + 1u]);
        if (hi < 0 || lo < 0) return (size_t)-1;
        out[i] = (char)((hi << 4) | lo);
    }
    out[blen] = '\0';
    return blen;
}

static void print_hex(const char *s, size_t len) {
    if (len == 0u) {
        putchar('-');
        return;
    }
    for (size_t i = 0u; i < len; i++) {
        printf("%02x", (unsigned char)s[i]);
    }
}

#define MAX_ALIASES 16u
#define MAX_TOK     2048u

int main(void) {
    char tok[MAX_TOK];
    char raw[1024];
    char prefix[1024];
    char alias_bufs[MAX_ALIASES][1024];
    char target_bufs[MAX_ALIASES][1024];
    sb_alias_entry_t aliases[MAX_ALIASES];

    while (scanf("%2047s", tok) == 1) {
        if (strcmp(tok, "NULL_ALIASES") == 0) {
            char raw_hex[MAX_TOK], pref_hex[MAX_TOK];
            size_t claimed_n = 0u;
            if (scanf("%2047s %2047s %zu", raw_hex, pref_hex, &claimed_n) != 3) break;
            size_t rlen = decode_hex(raw_hex, raw, sizeof(raw));
            (void)decode_hex(pref_hex, prefix, sizeof(prefix));
            char out[SB_MAX_PATH];
            memset(out, 0xA5, sizeof(out));
            bool ok = sb_galois_canonicalize(raw, rlen, NULL, claimed_n, prefix, out, sizeof(out));
            bool modified = (memcmp(out, "\xA5\xA5\xA5\xA5", 4) != 0);
            printf("%d %d ", ok ? 1 : 0, modified ? 1 : 0);
            if (modified) print_hex(out, strnlen(out, sizeof(out)));
            else putchar('-');
            putchar('\n');
            fflush(stdout);
            continue;
        }
        if (strcmp(tok, "OUT_CAP") == 0) {
            char raw_hex[MAX_TOK], pref_hex[MAX_TOK];
            size_t ocap = 0u;
            if (scanf("%2047s %2047s %zu", raw_hex, pref_hex, &ocap) != 3) break;
            size_t rlen = decode_hex(raw_hex, raw, sizeof(raw));
            (void)decode_hex(pref_hex, prefix, sizeof(prefix));
            char out[SB_MAX_PATH];
            memset(out, 0xA5, sizeof(out));
            bool ok = sb_galois_canonicalize(raw, rlen, NULL, 0u, prefix, out, ocap);
            bool modified = (memcmp(out, "\xA5\xA5\xA5\xA5", 4) != 0);
            printf("%d %d ", ok ? 1 : 0, modified ? 1 : 0);
            if (modified) print_hex(out, strnlen(out, sizeof(out)));
            else putchar('-');
            putchar('\n');
            fflush(stdout);
            continue;
        }
        char pref_hex[MAX_TOK];
        size_t n_aliases = 0u;
        if (scanf("%2047s %zu", pref_hex, &n_aliases) != 2) break;
        size_t rlen = decode_hex(tok, raw, sizeof(raw));
        (void)decode_hex(pref_hex, prefix, sizeof(prefix));
        if (n_aliases > MAX_ALIASES) n_aliases = MAX_ALIASES;
        for (size_t i = 0u; i < n_aliases; i++) {
            char ahex[MAX_TOK], thex[MAX_TOK];
            if (scanf("%2047s %2047s", ahex, thex) != 2) return 2;
            if (strcmp(ahex, "NULL") == 0) {
                aliases[i].alias = NULL;
            } else {
                (void)decode_hex(ahex, alias_bufs[i], sizeof(alias_bufs[i]));
                aliases[i].alias = alias_bufs[i];
            }
            if (strcmp(thex, "NULL") == 0) {
                aliases[i].target = NULL;
            } else {
                (void)decode_hex(thex, target_bufs[i], sizeof(target_bufs[i]));
                aliases[i].target = target_bufs[i];
            }
        }
        char out[SB_MAX_PATH];
        memset(out, 0xA5, sizeof(out));
        bool ok = sb_galois_canonicalize(raw, rlen, aliases, n_aliases, prefix, out, sizeof(out));
        bool modified = (memcmp(out, "\xA5\xA5\xA5\xA5", 4) != 0);
        printf("%d %d ", ok ? 1 : 0, modified ? 1 : 0);
        if (modified) print_hex(out, strnlen(out, sizeof(out)));
        else putchar('-');
        putchar('\n');
        fflush(stdout);
    }
    return 0;
}
