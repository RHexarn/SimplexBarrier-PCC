/* Minimal runnable C99 PoC for UBSan signed int64 overflow in sb_backup_step
 * and C99-vs-Python empty-target alias differential in sb_galois_canonicalize. */
#include <inttypes.h>
#include <stdio.h>
#include "simplex_barrier_pcc.h"

int main(void) {
    char out[SB_MAX_PATH];
    const sb_alias_entry_t al[1] = { { "/safe/a", "" } };
    bool c_ok = sb_galois_canonicalize("/safe/a/secret", 14u, al, 1u, "/safe/", out, sizeof(out));
    printf("C99_EMPTY_TARGET ok=%d (Python returns True, '/safe/a/secret'!)\n", c_ok ? 1 : 0);

    /* Also confirm len=255 without empty-target alias matches Python (True) */
    char p255[256];
    memcpy(p255, "/safe/", 6u);
    memset(p255 + 6u, 'a', 249u);
    p255[255] = '\0';
    bool c255 = sb_galois_canonicalize(p255, 255u, NULL, 0u, "/safe/", out, sizeof(out));
    printf("C99_LEN255 ok=%d out_len=%zu\n", c255 ? 1 : 0, c255 ? strlen(out) : 0u);

    /* Trigger actual UBSan signed int64_t overflow in sb_backup_step */
    sb_policy_t pol = {
        .alpha_lo_q = SB_SCALE_Q32 / 4,
        .d_max_q    = 0,
        .u_backup_q = SB_DOMAIN_LIMIT_Q32,
        .h_backup_q = 0,
        .blast_cap  = 100u,
        .dwell_max  = 10u
    };
    sb_state_t st = {
        .h_q = SB_DOMAIN_LIMIT_Q32,
        .cap_mask = 0xFFULL,
        .blast_used = 0u,
        .mode = SB_MODE_BACKUP,
        .clean_streak = 0u
    };
    for (int i = 0; i < 8; i++) {
        sb_backup_step(&pol, &st, 0, true);
        printf("step=%d h_q=%" PRId64 "\n", i + 1, st.h_q);
    }
    return 0;
}
