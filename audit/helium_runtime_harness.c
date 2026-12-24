/*
 * Read-only C99 test harness for SimplexBarrier-PCC runtime, DoS,
 * lease-abuse, overflow, and worst-case latency audit.
 */
#define _POSIX_C_SOURCE 200809L

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "simplex_barrier_pcc.h"

static int cmp_u64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a;
    uint64_t y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

int main(void) {
    /* 1. Permanent backup latch via backup_step exceeding SB_DOMAIN_LIMIT_Q32 (2^60) */
    {
        sb_policy_t pol = {
            .alpha_lo_q = SB_SCALE_Q32 / 4,
            .d_max_q    = 0,
            .u_backup_q = SB_DOMAIN_LIMIT_Q32, /* valid per sb_policy_valid! */
            .h_backup_q = SB_SCALE_Q32 / 2,
            .blast_cap  = 1000u,
            .dwell_max  = 1u
        };
        sb_state_t st = {
            .h_q = SB_SCALE_Q32,
            .cap_mask = 0xFFULL,
            .blast_used = 0u,
            .mode = SB_MODE_ACTIVE,
            .clean_streak = 0u
        };
        sb_proposal_t bad_once = {
            .h_hi_q = st.h_q, .u_q = 0, .d_env_q = 0, .farkas_lam = 1,
            .req_cap = 1u, .new_cap_mask = 0xFFULL, .action_cost = 0u,
            .canon_safe = false, /* single bad path triggers backup */
            .e_process_trig = false, .soft_stage = false, .lease_commit = false
        };
        sb_reason_t r1 = sb_shield_step(&pol, &st, &bad_once, 0);
        /* On tick 1: backup_step runs, h_q = 2^32 + 2^60 > SB_DOMAIN_LIMIT_Q32, mode becomes ACTIVE (dwell_max=1)! */
        sb_proposal_t benign = {
            .h_hi_q = st.h_q, .u_q = 0, .d_env_q = 0, .farkas_lam = 1,
            .req_cap = 1u, .new_cap_mask = 0xFFULL, .action_cost = 0u,
            .canon_safe = true, .e_process_trig = false, .soft_stage = false, .lease_commit = false
        };
        sb_reason_t r2 = sb_shield_step(&pol, &st, &benign, 0);
        sb_reason_t r3 = sb_shield_step(&pol, &st, &benign, 0);
        printf("TEST_DOMAIN_LATCH valid=%d r1=%d r2=%d r3=%d h_q_gt_limit=%d mode=%d\n",
               sb_policy_valid(&pol) ? 1 : 0, (int)r1, (int)r2, (int)r3,
               (st.h_q > SB_DOMAIN_LIMIT_Q32) ? 1 : 0, (int)st.mode);
    }

    /* 2. Signed int64 overflow in sb_backup_step (run under UBSan!) */
    {
        sb_policy_t pol = {
            .alpha_lo_q = SB_SCALE_Q32 / 4,
            .d_max_q    = 0,
            .u_backup_q = SB_DOMAIN_LIMIT_Q32,
            .h_backup_q = SB_SCALE_Q32 / 2,
            .blast_cap  = 1000u,
            .dwell_max  = 10u
        };
        sb_state_t st = {
            .h_q = SB_DOMAIN_LIMIT_Q32,
            .cap_mask = 0xFFULL,
            .blast_used = 0u,
            .mode = SB_MODE_BACKUP,
            .clean_streak = 0u
        };
        int wrapped = 0;
        for (int i = 0; i < 8; i++) {
            /* Stop just before UB or let UBSan report? Test with uint64_t check first! */
            int64_t prev = st.h_q;
            if ((uint64_t)prev + (uint64_t)pol.u_backup_q > (uint64_t)INT64_MAX) {
                printf("TEST_INT64_OVERFLOW_WOULD_TRIGGER at_step=%d prev_h_q=%" PRId64 " u_backup=%" PRId64 "\n",
                       i + 1, prev, pol.u_backup_q);
                wrapped = 1;
                break;
            }
            sb_backup_step(&pol, &st, 0, true);
        }
        if (!wrapped) printf("TEST_INT64_OVERFLOW_WOULD_TRIGGER=0\n");
    }

    /* 3. dwell_max = 0 and dwell_max = UINT32_MAX accepted by sb_policy_valid */
    {
        sb_policy_t p0 = {
            .alpha_lo_q = SB_SCALE_Q32 / 4, .d_max_q = 0, .u_backup_q = 100,
            .h_backup_q = 0, .blast_cap = 0, .dwell_max = 0u
        };
        sb_policy_t pmax = p0;
        pmax.dwell_max = UINT32_MAX;
        printf("TEST_POLICY_EDGE valid_dwell0=%d valid_dwell_u32max=%d valid_blast0=%d\n",
               sb_policy_valid(&p0) ? 1 : 0, sb_policy_valid(&pmax) ? 1 : 0, sb_policy_valid(&p0) ? 1 : 0);
    }

    /* 4. Unlimited lease_commit=false & action_cost=0 abuse */
    {
        sb_policy_t pol = {
            .alpha_lo_q = SB_SCALE_Q32 / 4, .d_max_q = SB_SCALE_Q32 / 8,
            .u_backup_q = SB_SCALE_Q32 / 4, .h_backup_q = SB_SCALE_Q32 / 2,
            .blast_cap = 100u, .dwell_max = 2u
        };
        sb_state_t st = {
            .h_q = SB_SCALE_Q32, .cap_mask = 0xFFULL, .blast_used = 0u,
            .mode = SB_MODE_ACTIVE, .clean_streak = 0u
        };
        int ok_lease = 0;
        for (int i = 0; i < 1000; i++) {
            sb_proposal_t p = {
                .h_hi_q = st.h_q, .u_q = 0, .d_env_q = 0, .farkas_lam = 1,
                .req_cap = 1u, .new_cap_mask = 0xFFULL, .action_cost = 100u,
                .canon_safe = true, .e_process_trig = false,
                .soft_stage = (i % 2 == 0), .lease_commit = false
            };
            if (sb_shield_step(&pol, &st, &p, 0) == SB_OK) ok_lease++;
        }
        int ok_zero = 0;
        for (int i = 0; i < 1000; i++) {
            sb_proposal_t p = {
                .h_hi_q = st.h_q, .u_q = 0, .d_env_q = 0, .farkas_lam = 1,
                .req_cap = 1u, .new_cap_mask = 0xFFULL, .action_cost = 0u,
                .canon_safe = true, .e_process_trig = false,
                .soft_stage = false, .lease_commit = true
            };
            if (sb_shield_step(&pol, &st, &p, 0) == SB_OK) ok_zero++;
        }
        printf("TEST_LEASE_AND_ZERO_COST ok_lease=%d ok_zero=%d blast_used=%" PRIu64 " final_mode=%d\n",
               ok_lease, ok_zero, st.blast_used, (int)st.mode);
    }

    /* 5. Worst-case C99 latency (8-hop alias chain + 240-byte path + 3-pass encoding) */
    {
        const sb_alias_entry_t chain[] = {
            { "/safe/a0", "/safe/a1" },
            { "/safe/a1", "/safe/a2" },
            { "/safe/a2", "/safe/a3" },
            { "/safe/a3", "/safe/a4" },
            { "/safe/a4", "/safe/a5" },
            { "/safe/a5", "/safe/a6" },
            { "/safe/a6", "/safe/a7" },
            { "/safe/a7", "/safe/ok" },
        };
        char path[SB_MAX_PATH];
        /* Build a long 3-layer percent-encoded alias path near SB_MAX_PATH */
        const char *head = "/safe/a0/";
        strcpy(path, head);
        size_t pos = strlen(head);
        while (pos + 12u < 240u) {
            memcpy(path + pos, "%252561/", 8u); /* 3-layer encoded 'a/' */
            pos += 8u;
        }
        path[pos] = '\0';

        sb_policy_t pol = {
            .alpha_lo_q = SB_SCALE_Q32 / 4, .d_max_q = SB_SCALE_Q32 / 8,
            .u_backup_q = SB_SCALE_Q32 / 4, .h_backup_q = SB_SCALE_Q32 / 2,
            .blast_cap = 1000000000ULL, .dwell_max = 3u
        };
        char canon[SB_MAX_PATH];
        const size_t N = 50000u;
        uint64_t *lat_ns = (uint64_t *)malloc(N * sizeof(uint64_t));
        volatile uint64_t sink = 0u;
        int ok_count = 0;

        for (size_t i = 0; i < N; i++) {
            sb_state_t st = { .h_q = SB_SCALE_Q32, .cap_mask = 0xFFULL, .blast_used = 0u, .mode = SB_MODE_ACTIVE, .clean_streak = 0u };
            struct timespec t0, t1;
            clock_gettime(CLOCK_MONOTONIC, &t0);
            bool c_ok = sb_galois_canonicalize(path, pos, chain, 8u, "/safe/", canon, sizeof(canon));
            sb_proposal_t prop = {
                .h_hi_q = st.h_q, .u_q = 0, .d_env_q = 0, .farkas_lam = 1,
                .req_cap = 1u, .new_cap_mask = 0xFFULL, .action_cost = 1u,
                .canon_safe = c_ok, .e_process_trig = false, .soft_stage = false, .lease_commit = true
            };
            sb_reason_t r = sb_shield_step(&pol, &st, &prop, 0);
            clock_gettime(CLOCK_MONOTONIC, &t1);
            if (c_ok && r == SB_OK) ok_count++;
            sink += (uint64_t)r;
            lat_ns[i] = (uint64_t)(t1.tv_sec - t0.tv_sec) * 1000000000ULL + (uint64_t)(t1.tv_nsec - t0.tv_nsec);
        }
        qsort(lat_ns, N, sizeof(uint64_t), cmp_u64);
        printf("TEST_WORST_CASE_LATENCY path_len=%zu ok_count=%d p50_ns=%" PRIu64 " p99_ns=%" PRIu64 " p999_ns=%" PRIu64 " max_ns=%" PRIu64 " sink=%" PRIu64 "\n",
               pos, ok_count, lat_ns[N/2], lat_ns[(size_t)(0.99 * (double)N)],
               lat_ns[(size_t)(0.999 * (double)N)], lat_ns[N-1], (uint64_t)sink);
        free(lat_ns);
    }

    /* 6. Invalid enum mode silently accepted & treated as ACTIVE */
    {
        sb_policy_t pol = {
            .alpha_lo_q = SB_SCALE_Q32 / 4, .d_max_q = 0, .u_backup_q = SB_SCALE_Q32 / 4,
            .h_backup_q = SB_SCALE_Q32 / 2, .blast_cap = 100u, .dwell_max = 2u
        };
        sb_state_t st = { .h_q = SB_SCALE_Q32, .cap_mask = 0xFFULL, .blast_used = 0u, .mode = (sb_mode_t)99, .clean_streak = 0u };
        sb_proposal_t p = {
            .h_hi_q = st.h_q, .u_q = 0, .d_env_q = 0, .farkas_lam = 1,
            .req_cap = 1u, .new_cap_mask = 0xFFULL, .action_cost = 1u,
            .canon_safe = true, .e_process_trig = false, .soft_stage = false, .lease_commit = true
        };
        sb_reason_t r = sb_shield_step(&pol, &st, &p, 0);
        printf("TEST_INVALID_MODE r=%d new_mode=%d\n", (int)r, (int)st.mode);
    }

    return 0;
}
