#!/usr/bin/env bash
# opus v6 cleanroom: compile + run every C test under strict flags + sanitizers (outputs in /tmp/opus_v6)
set -u
SRC="/mnt/p/Inventor/Finished Branches/SimplexBarrier-PCC"
OUT=/tmp/opus_v6
rm -rf "$OUT"; mkdir -p "$OUT"
cp -r "$SRC"/simplex_barrier_pcc.h "$SRC"/sb_exec_shim.h "$SRC"/tests "$OUT"/
cd "$OUT"
STRICT="-std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -Wsign-conversion -Wshadow -Wstrict-prototypes -Wcast-qual"
run() { echo "=== $1"; shift; "$@" > "$OUT/log.txt" 2>&1; rc=$?; tail -n 6 "$OUT/log.txt"; echo "rc=$rc"; }
for cc in gcc clang; do
  run "$cc strict+asan/ubsan test_simplex_c99" bash -c "$cc $STRICT -fsanitize=address,undefined -fno-sanitize-recover=all -I. tests/test_simplex_c99.c -lm -o t_$cc && ./t_$cc"
done
run "clang strict+asan/ubsan test_toctou_race" bash -c "clang $STRICT -fsanitize=address,undefined -fno-sanitize-recover=all -pthread -I. tests/test_toctou_race.c -o toctou && ./toctou"
run "gcc strict+asan/ubsan test_toctou_race" bash -c "gcc $STRICT -fsanitize=address,undefined -fno-sanitize-recover=all -pthread -I. tests/test_toctou_race.c -o toctou_g && ./toctou_g"
run "clang TSan test_concurrency_c99" bash -c "clang $STRICT -g -fsanitize=thread -pthread -I. tests/test_concurrency_c99.c -o tsan && ./tsan"
run "clang -O0 -m32? (skip) / -fsanitize=integer (implicit conv) test_simplex_c99" bash -c "clang $STRICT -fsanitize=undefined,integer,implicit-conversion -fno-sanitize-recover=all -I. tests/test_simplex_c99.c -lm -o t_int && ./t_int"
run "libFuzzer 60s" bash -c "clang -std=c99 -O1 -g -fsanitize=fuzzer,address,undefined -I. tests/fuzz_simplex.c -o fz && ./fz -max_total_time=60 -print_final_stats=1"
