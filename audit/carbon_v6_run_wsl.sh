#!/usr/bin/env bash
set -euo pipefail
clang --version | head -n 1
gcc --version | head -n 1

FLAGS=(-std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -Wsign-conversion -Wshadow -Wstrict-prototypes -Wcast-qual)

echo "=== 1. Clang ASan+UBSan Unit Suite ==="
clang "${FLAGS[@]}" -fsanitize=address,undefined -fno-omit-frame-pointer -I. tests/test_simplex_c99.c -lm -o /tmp/carbon_v6_unit_clang
/tmp/carbon_v6_unit_clang

echo "=== 2. GCC 16 ASan+UBSan Unit Suite ==="
gcc "${FLAGS[@]}" -fsanitize=address,undefined -fno-omit-frame-pointer -I. tests/test_simplex_c99.c -lm -o /tmp/carbon_v6_unit_gcc
/tmp/carbon_v6_unit_gcc

echo "=== 3. Clang ASan+UBSan Live POSIX openat2 TOCTOU Race ==="
clang "${FLAGS[@]}" -pthread -fsanitize=address,undefined -I. tests/test_toctou_race.c -o /tmp/carbon_v6_race_asan
/tmp/carbon_v6_race_asan

echo "=== 4. Clang TSan 8-Thread Concurrency Stress ==="
clang "${FLAGS[@]}" -pthread -fsanitize=thread -I. tests/test_concurrency_c99.c -o /tmp/carbon_v6_conc_tsan
/tmp/carbon_v6_conc_tsan

echo "=== 5. Clang ASan+UBSan 8-Thread Concurrency Stress ==="
clang "${FLAGS[@]}" -pthread -fsanitize=address,undefined -I. tests/test_concurrency_c99.c -o /tmp/carbon_v6_conc_asan
/tmp/carbon_v6_conc_asan

echo "=== 6. Clang libFuzzer (100,000 runs, ASan+UBSan) ==="
clang -std=c99 -O2 -g -Wall -Wextra -Werror -fsanitize=fuzzer,address,undefined -I. tests/fuzz_simplex.c -o /tmp/carbon_v6_fuzz
/tmp/carbon_v6_fuzz -runs=100000 -max_len=512 2>&1 | tail -n 8
