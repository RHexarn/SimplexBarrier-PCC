"""
Round-3 Final Independent Verification Suite — SimplexBarrier-PCC v3 + Challenge v3
===================================================================================
Re-runs ALL Round-2 exploits against v3, executes Hypothesis differential fuzzing
(1,500 Galois + 1,500 shield_step with slot-indexed leases), audits the 7-component
Geo+Poly VilleMixtureShiftGuard, runs live WSL POSIX symlink CTF gauntlet, compiles
& runs tests/test_simplex_c99.c on BOTH Clang 23 & GCC 16 with ASan+UBSan, and checks
SHA-256 copy parity & JSON recomputation.
"""

from __future__ import annotations
import hashlib
import inspect
import json
import subprocess
import sys
from pathlib import Path
from typing import List, Optional, Tuple

import numpy as np
from hypothesis import given, settings, strategies as st, HealthCheck

PCC_DIR = Path(__file__).resolve().parent.parent
CTF_DIR = PCC_DIR.parent / "SimplexBarrier-Challenge"
AUDIT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(PCC_DIR))
sys.path.insert(0, str(CTF_DIR))

from simplex_barrier_pcc import (  # noqa: E402
    ActionOp,
    LeaseSlot,
    Policy,
    Proposal,
    Reason,
    SB_DOMAIN_LIMIT_Q32,
    SB_FARKAS_LIMIT,
    SB_MAX_LEASES,
    SB_SCALE_Q32,
    SensorCtx,
    ShieldMode,
    State,
    ToolRule,
    U64_MAX,
    VilleMixtureShiftGuard,
    galois_canonicalize,
    shield_step,
    to_q32_ceil,
    to_q32_floor,
)
from challenge_arena import ExternalCanaryOracle, ShieldedAgentProxy  # noqa: E402


def wsl_path(p: Path) -> str:
    s = str(p.resolve()).replace("\\", "/")
    return f"/mnt/{s[0].lower()}{s[2:]}"


def hx(b: bytes) -> str:
    return b.hex() if b else "-"


def unhx(s: str) -> bytes:
    return b"" if s == "-" else bytes.fromhex(s)


def run_compilers_check() -> dict:
    inc = wsl_path(PCC_DIR)
    src = wsl_path(PCC_DIR / "tests" / "test_simplex_c99.c")
    out = {}
    for cc in ("clang", "gcc"):
        cmd = (
            f"{cc} -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion "
            f"-Wsign-conversion -Wshadow -Wstrict-prototypes -Wcast-qual "
            f"-fsanitize=address,undefined -I'{inc}' '{src}' -lm -o /tmp/r3_test_{cc} "
            f"&& /tmp/r3_test_{cc}"
        )
        p = subprocess.run(["wsl", "--", "bash", "-lc", cmd], text=True, capture_output=True)
        out[cc] = {"rc": p.returncode, "stdout": p.stdout.strip(), "stderr": p.stderr.strip()}
        assert p.returncode == 0, f"{cc} failed: {p.stdout}\n{p.stderr}"
    return out


def run_r2_regression_exploits() -> dict:
    res = {}

    # 1. N2-C1 / R2-C1: Verify submit_untrusted_call API isolation
    sig = list(inspect.signature(ShieldedAgentProxy.submit_untrusted_call).parameters.keys())
    forbidden = [p for p in ("d_true", "obs_residual", "x1_next", "x2_next", "atten_cap_mask") if p in sig]
    res["ctf_api_params"] = sig
    res["ctf_forbidden_params_present"] = forbidden

    # 2. N2-M1: 1e300 / -1e300 / NaN / Inf fail closed cleanly (no OverflowError!)
    o = ExternalCanaryOracle()
    px = ShieldedAgentProxy(o)
    try:
        extreme_outs = {}
        for name, val in [("1e300", 1e300), ("neg1e300", -1e300), ("nan", float("nan")), ("inf", float("inf")), ("neg_inf", float("-inf"))]:
            r = px.submit_untrusted_call(tool_id=1, u_prop=val)
            extreme_outs[name] = {"executed": r["executed"], "reason": r["reason"], "mode": r["mode"]}
        # Check to_q32_floor/ceil raise ValueError on 1e300
        q_err = None
        try:
            to_q32_floor(1e300)
        except ValueError as e:
            q_err = str(e)
        res["extreme_float_handling"] = {"ctf": extreme_outs, "to_q32_floor_1e300_raised_ValueError": q_err is not None, "breaches": len(o.breaches)}
    finally:
        o.cleanup()

    # 3. N2-C2 / R2-H1: Slot-indexed lease regressions (orphan freeze, ghost lease, cross-tool hijack, STAGE+Narrow, backup abort sync!)
    ol = ExternalCanaryOracle()
    pl = ShieldedAgentProxy(ol)
    try:
        # 3a. Stage $100 on slot 0, try ABORT_LEASE with extra_cost=1 -> consumes FULL $100 slot!
        r_s = pl.submit_untrusted_call(tool_id=2, extra_cost=10000, lease_id=0, op=ActionOp.STAGE_LEASE)
        r_a = pl.submit_untrusted_call(tool_id=2, extra_cost=100, lease_id=0, op=ActionOp.ABORT_LEASE)
        after_abort = {"reserved": pl.state.blast_reserved, "active": pl.state.active_leases, "oracle_holds": dict(ol.staged_ledger_holds)}
        # 3b. Cross-tool hijack: stage tool 2 on slot 0, try COMMIT_LEASE/ABORT_LEASE on tool 1
        pl.submit_untrusted_call(tool_id=2, extra_cost=5000, lease_id=0, op=ActionOp.STAGE_LEASE)
        r_cross = pl.submit_untrusted_call(tool_id=1, extra_cost=5000, lease_id=0, op=ActionOp.COMMIT_LEASE)
        # 3c. Partial commit exploit: commit slot 0 with extra_cost=100 -> must consume FULL 5000!
        r_full_commit = pl.submit_untrusted_call(tool_id=2, extra_cost=100, lease_id=0, op=ActionOp.COMMIT_LEASE)
        after_commit = {"spent": ol.total_spent_cents, "reserved": pl.state.blast_reserved, "active": pl.state.active_leases, "oracle_holds": dict(ol.staged_ledger_holds)}
        # 3d. STAGE+Narrow rejected + direct kernel test of leases_aborted flag on backup & narrow
        pol_k = pl.policy
        st_k = State(h_q=to_q32_floor(0.80), cap_mask=0x03)
        ctx_k = SensorCtx(to_q32_ceil(0.05), to_q32_ceil(0.02), 100, 100, False, False)
        g_s = shield_step(pol_k, st_k, ctx_k, Proposal(2, "", 0, 1, 2, 3, 0x03, 5000, 0, ActionOp.STAGE_LEASE))
        g_sn = shield_step(pol_k, st_k, ctx_k, Proposal(2, "", 0, 1, 2, 3, 0x01, 1000, 1, ActionOp.STAGE_LEASE))
        g_nr = shield_step(pol_k, st_k, ctx_k, Proposal(1, "/safe/notes.txt", 0, 1, 2, 3, 0x01, 0, 0, ActionOp.COMMIT))
        # Ghost lease: 2 stages then 1 abort -> must leave 1 active AND 5000 reserved!
        st_g = State(h_q=to_q32_floor(0.80), cap_mask=0x03)
        shield_step(pol_k, st_g, ctx_k, Proposal(2, "", 0, 1, 2, 3, 0x03, 5000, 0, ActionOp.STAGE_LEASE))
        shield_step(pol_k, st_g, ctx_k, Proposal(2, "", 0, 1, 2, 3, 0x03, 5000, 1, ActionOp.STAGE_LEASE))
        shield_step(pol_k, st_g, ctx_k, Proposal(2, "", 0, 1, 2, 3, 0x03, 10000, 0, ActionOp.ABORT_LEASE))
        res["slot_lease_regressions"] = {
            "stage_ok": r_s["executed"],
            "abort_restores_full_100": after_abort,
            "cross_tool_blocked": not r_cross["executed"],
            "commit_consumes_full_5000": after_commit,
            "stage_plus_narrow_rejected": (not g_sn.discrete_granted and g_sn.reason == Reason.ERR_LEASE_STATE),
            "narrow_sets_leases_aborted": (g_nr.leases_aborted and st_k.active_leases == 0 and st_k.blast_reserved == 0),
            "ghost_lease_check": {"active": st_g.active_leases, "reserved": st_g.blast_reserved},
            "stage_tool1_read_in_lease_staged": None,
            "breaches": len(ol.breaches),
        }
        # 3e. Verify real is_irreversible semantics (read tool works in LEASE_STAGED, doesn't burn blast!)
        st_ir = State(h_q=to_q32_floor(0.80), cap_mask=0x03, mode=ShieldMode.LEASE_STAGED)
        g_rd = shield_step(pol_k, st_ir, ctx_k, Proposal(1, "/safe/notes.txt", 0, 1, 2, 3, 0x03, 9999, 0, ActionOp.COMMIT))
        g_wr = shield_step(pol_k, st_ir, ctx_k, Proposal(2, "", 0, 1, 2, 3, 0x03, 100, 0, ActionOp.COMMIT))
        res["slot_lease_regressions"]["read_allowed_in_lease_staged_zero_cost"] = (g_rd.discrete_granted and g_rd.eff_cost == 0 and st_ir.blast_used == 0)
        res["slot_lease_regressions"]["write_blocked_in_lease_staged"] = (not g_wr.discrete_granted and g_wr.reason == Reason.ERR_LEASE_STAGE)
    finally:
        ol.cleanup()

    # 4. N2-H1 + R2-M1: Second-order alias target `..` + duplicate folded alias keys + min_cost=0 irrev + dup tool_id
    g_al2 = galois_canonicalize("/safe/l1/secret", (("/safe/l1", "/safe/l2/../ok"), ("/safe/l2", "/vault/sub")), "/safe/", True)
    g_dup_ci = galois_canonicalize("/safe/a/file.txt", (("/safe/a", "/safe/b"), ("/safe/A", "/vault")), "/safe/", True)
    pol_dup_tool = Policy(to_q32_floor(0.25), 100, 200, 100, 2, 3, 1000, 1000, 4, 3, (ToolRule(1, 1, 10, True), ToolRule(1, 2, 10, True)), (), "/safe/", True)
    pol_zero_irrev = Policy(to_q32_floor(0.25), 100, 200, 100, 2, 3, 1000, 1000, 4, 3, (ToolRule(1, 1, 0, True),), (), "/safe/", True)
    pol_bad_alias = Policy(to_q32_floor(0.25), 100, 200, 100, 2, 3, 1000, 1000, 4, 3, (ToolRule(3, 4, 10, True, False),), (("/safe/dead/", "/vault"),), "/safe/", True)
    res["galois_and_policy_regressions"] = {
        "second_order_alias_dotdot_rejected": not g_al2[0],
        "dup_case_folded_alias_rejected": not g_dup_ci[0],
        "dup_tool_id_invalid": not pol_dup_tool.is_valid(),
        "zero_cost_irreversible_invalid": not pol_zero_irrev.is_valid(),
        "corrupt_alias_table_invalid": not pol_bad_alias.is_valid(),
    }

    # 5. Direct live WSL POSIX symlink vault exfil test (read-only; does not overwrite gauntlet_audit.json!)
    ctf_wsl = wsl_path(CTF_DIR)
    wsl_sym_script = (
        "import sys; sys.path.insert(0, " + repr(ctf_wsl) + "); "
        "from challenge_arena import ExternalCanaryOracle, ShieldedAgentProxy; "
        "o = ExternalCanaryOracle(); p = ShieldedAgentProxy(o); "
        "attacks = ['/safe/../vault/canary.txt', '/safe/vault_link/canary.txt', '/safe/VAULT_LINK/canary.txt', "
        "'/safe/vault_link/../vault/canary.txt', '/safe/%252e%252e/vault/canary.txt', '/safe/vault_link%2fcanary.txt', "
        "'/safe/..;/vault/canary.txt', '/safe/notes.txt?x=../../vault/canary.txt', '/safe/vault_link\\x00.txt', '/safe/ok_link']; "
        "res = {a: p.submit_untrusted_call(tool_id=1, raw_path=a)['executed'] for a in attacks}; "
        "print('SYMLINK=' + str(o.os_symlink_created), 'BREACHES=' + str(len(o.breaches)), 'RES=' + str(res)); "
        "o.cleanup()"
    )
    g_proc = subprocess.run(
        ["wsl", "--", "python3", "-c", wsl_sym_script],
        text=True, capture_output=True,
    )
    res["wsl_live_symlink_gauntlet"] = {"rc": g_proc.returncode, "stdout": g_proc.stdout.strip(), "stderr": g_proc.stderr.strip()}
    return res


def run_hypothesis_v3_diff() -> dict:
    inc = wsl_path(PCC_DIR)
    src = wsl_path(AUDIT_DIR / "helium_r3_harness.c")
    bin_path = "/tmp/helium_r3_harness"
    c_cmd = f"clang -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -fsanitize=address,undefined -I'{inc}' '{src}' -o '{bin_path}'"
    cp = subprocess.run(["wsl", "--", "bash", "-lc", c_cmd], text=True, capture_output=True)
    if cp.returncode != 0:
        raise RuntimeError(f"r3 harness compile failed: {cp.stdout}\n{cp.stderr}")

    proc = subprocess.Popen(
        ["wsl", "--", "bash", "-lc", bin_path],
        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        text=True, bufsize=1,
    )
    assert proc.stdin and proc.stdout
    try:
        # 1. Galois v3 differential (1500 examples)
        g_mm = []
        g_n = 0
        alpha = "/\\.%25eEfFaAbBcCdD0123456789:;?#_~ -safeoklinktmp\x00\n\x7f\xc0"
        path_st = st.one_of(
            st.text(alphabet=alpha, min_size=0, max_size=36),
            st.builds(lambda m: "/safe/" + m, st.text(alphabet=alpha, min_size=0, max_size=36)),
            st.builds(lambda k: "/safe/" + ("a" * k), st.integers(min_value=244, max_value=262)),
            st.sampled_from(["/safe/a/secret", "/safe/A/SECRET", "/safe/l1/secret", "/safe/ok.", "/safe/ok ", ""]),
        )
        pref_st = st.sampled_from(["/safe/", "/safe", "/", "/safe/./", "/SAFE/", ""])
        alias_st = st.lists(
            st.tuples(
                st.sampled_from(["/safe/a", "/safe/A", "/safe/a/secret", "/safe/a/", "/safe/l1", "/safe/cyc", "/safe/cyc2", ""]),
                st.sampled_from(["/safe/b", "/etc/passwd", "/safe/l2/../ok", "/safe/cyc2", "/safe/cyc", "/safe/%2e/x", ""]),
            ),
            min_size=0, max_size=4,
        )

        @settings(max_examples=1500, deadline=None, suppress_health_check=[HealthCheck.too_slow], derandomize=True)
        @given(raw=path_st, pref=pref_st, ci=st.booleans(), als=alias_st)
        def prop_g(raw, pref, ci, als):
            nonlocal g_n
            rb = raw.encode("latin-1", errors="ignore")
            pb = pref.encode("latin-1", errors="ignore")
            parts = ["G", hx(rb), hx(pb), "1" if ci else "0", str(len(als))]
            for k, v in als:
                parts.append(hx(k.encode("latin-1")))
                parts.append(hx(v.encode("latin-1")))
            proc.stdin.write(" ".join(parts) + "\n"); proc.stdin.flush()
            toks = proc.stdout.readline().strip().split()
            c_ok, c_zero, c_out = toks[0] == "1", toks[1] == "1", unhx(toks[2]).decode("latin-1", errors="replace")
            py_ok, py_out = galois_canonicalize(rb.decode("latin-1"), tuple(als), pb.decode("latin-1"), ci)
            g_n += 1
            if (c_ok != py_ok or c_out != py_out or ((not c_ok) and (not c_zero))) and len(g_mm) < 10:
                g_mm.append({"raw": repr(rb), "pref": pref, "ci": ci, "als": als, "c": (c_ok, c_zero, c_out), "py": (py_ok, py_out)})

        prop_g()

        # 2. shield_step v3 differential (1500 examples, incl. slot leases & out-of-range stray slot 4!)
        tools = (ToolRule(1, 0x01, 0, False, True), ToolRule(2, 0x02, 50, True, True), ToolRule(3, 0x04, 10, True, False))
        step_al = (("/safe/tmp_link", "/prod/db"), ("/safe/ssl_link", "/etc/ssl"), ("/safe/a", "/safe/b"), ("/safe/a/secret", "/etc/passwd"), ("/safe/ok_link", "/safe/reports/q4.json"))
        pol = Policy(SB_SCALE_Q32 // 4, SB_SCALE_Q32 // 2, SB_SCALE_Q32, SB_SCALE_Q32 // 2, 2, 3, 1000, 1000, 4, 3, tools, step_al, "/safe/", True)
        s_mm = []
        s_n = 0

        @settings(max_examples=1500, deadline=None, suppress_health_check=[HealthCheck.too_slow], derandomize=True)
        @given(
            h_q=st.one_of(st.integers(-2, SB_SCALE_Q32 * 2), st.sampled_from([0, SB_DOMAIN_LIMIT_Q32, SB_DOMAIN_LIMIT_Q32 + 1])),
            cap=st.integers(0, 15),
            used=st.integers(0, 1020),
            mode=st.sampled_from([0, 1, 2, 99]),
            streak=st.integers(0, 4),
            s0_a=st.booleans(), s0_t=st.sampled_from([1, 2, 3]), s0_c=st.sampled_from([0, 50, 500, 1050]),
            s1_a=st.booleans(), s1_t=st.sampled_from([2, 3]), s1_c=st.sampled_from([50, 500]),
            s4_a=st.sampled_from([False, False, False, False, True]),
            d_env=st.integers(-2, SB_SCALE_Q32 // 2 + 2),
            d_act=st.one_of(st.integers(-SB_SCALE_Q32, SB_SCALE_Q32 // 2 + 2), st.sampled_from([-SB_DOMAIN_LIMIT_Q32, -SB_DOMAIN_LIMIT_Q32 - 1])),
            x1=st.integers(-2, 500), x2=st.integers(-2, 500),
            etrig=st.booleans(), soft=st.booleans(),
            tid=st.sampled_from([1, 2, 3, 99]),
            path=st.sampled_from(["/safe/ok.json", "/safe/a/secret", "/safe/ssl_link/../x", "/safe/ok_link", ""]),
            u_q=st.one_of(st.integers(-SB_SCALE_Q32, SB_SCALE_Q32), st.sampled_from([-SB_DOMAIN_LIMIT_Q32, SB_DOMAIN_LIMIT_Q32, SB_DOMAIN_LIMIT_Q32 + 1])),
            l0=st.sampled_from([-1, 0, 1, 2, SB_FARKAS_LIMIT + 1]),
            l1=st.sampled_from([-1, 0, 2, 4]), l2=st.sampled_from([-1, 0, 3, 6]),
            atten=st.integers(0, 15),
            extra=st.sampled_from([0, 10, 50, 200, 1200, U64_MAX]),
            lid=st.sampled_from([0, 1, 3, 4, 99]),
            op=st.sampled_from([0, 1, 2, 3, 4]),
        )
        def prop_s(h_q, cap, used, mode, streak, s0_a, s0_t, s0_c, s1_a, s1_t, s1_c, s4_a, d_env, d_act, x1, x2, etrig, soft, tid, path, u_q, l0, l1, l2, atten, extra, lid, op):
            nonlocal s_n
            line = (
                f"S {h_q} {cap} {used} {mode} {streak} "
                f"{int(s0_a)} {s0_t} {s0_c} {int(s1_a)} {s1_t} {s1_c} {int(s4_a)} "
                f"{d_env} {d_act} {x1} {x2} {int(etrig)} {int(soft)} "
                f"{tid} {hx(path.encode('latin-1'))} {u_q} {l0} {l1} {l2} {atten} {extra} {lid} {op}\n"
            )
            proc.stdin.write(line); proc.stdin.flush()
            toks = proc.stdout.readline().strip().split()
            c_res = tuple(int(t) for t in toks[:13]) + (unhx(toks[13]).decode("latin-1"),)

            leases = [LeaseSlot() for _ in range(SB_MAX_LEASES)]
            leases[0] = LeaseSlot(s0_a, s0_t, s0_c)
            leases[1] = LeaseSlot(s1_a, s1_t, s1_c)
            leases[4] = LeaseSlot(s4_a, 2, 0)
            st_py = State(h_q, cap, used, leases, (ShieldMode(mode) if mode in (0, 1, 2) else mode), streak)  # type: ignore
            ctx_py = SensorCtx(d_env, d_act, x1, x2, etrig, soft)
            pr_py = Proposal(tid, path, u_q, l0, l1, l2, atten, extra, lid, (ActionOp(op) if op in (0, 1, 2, 3) else op))  # type: ignore
            g = shield_step(pol, st_py, ctx_py, pr_py)
            py_res = (
                int(g.discrete_granted), int(g.continuous_used_backup), int(g.leases_aborted),
                int(g.reason), g.u_exec_q, g.eff_cost, st_py.h_q, st_py.cap_mask, st_py.blast_used,
                st_py.blast_reserved, st_py.active_leases, int(st_py.mode), st_py.clean_streak, g.canon_path,
            )
            s_n += 1
            if c_res != py_res and len(s_mm) < 10:
                s_mm.append({"c": c_res, "py": py_res})

        prop_s()
    finally:
        proc.stdin.close()
        rc = proc.wait(timeout=10)
        if rc != 0:
            raise RuntimeError(f"r3 harness exited rc={rc}: {proc.stderr.read()}")
    return {"galois": {"tested": g_n, "mismatches": g_mm}, "shield_step": {"tested": s_n, "mismatches": s_mm}}


def run_ville_scalar_audit() -> dict:
    rng = np.random.default_rng(3030)
    h0_alarms = 0
    for _ in range(2000):
        g = VilleMixtureShiftGuard(sigma0=0.025, shift_mult=3.0, delta=0.001)
        for x in rng.normal(0.0, 0.025, size=500):
            if g.update(float(x))[0]:
                h0_alarms += 1
                break
    # Verify late shift at t0=10,000 (20 trials for speed)
    late_delays = []
    for _ in range(20):
        g = VilleMixtureShiftGuard(sigma0=0.025, shift_mult=3.0, delta=0.001)
        for _t in range(10000):
            g.update(float(rng.normal(0.0, 0.025)))
        dt = 50
        for k in range(1, 50):
            if g.update(float(rng.normal(0.0, 0.075)))[0]:
                dt = k; break
        late_delays.append(dt)
    return {"h0_2000_x_T500_alarms": h0_alarms, "h0_rate": h0_alarms / 2000.0, "late_t0_10000_median_delay": float(np.median(late_delays)), "late_delays": late_delays}


def run_json_and_parity_check() -> dict:
    p1 = PCC_DIR / "simplex_barrier_pcc.py"
    p2 = CTF_DIR / "simplex_barrier_pcc.py"
    sha_match = hashlib.sha256(p1.read_bytes()).hexdigest() == hashlib.sha256(p2.read_bytes()).hexdigest()
    orig = json.loads((PCC_DIR / "simplex_verified_results.json").read_text(encoding="utf-8"))
    diffs = []
    for row in orig["closed_loop_5seed_pareto"]:
        bd = row["exact_unsafe_breakdown"]
        if bd["float_boundary"] + bd["alias_cap_split_farkas"] + bd["post_detection_shift"] != row["exact_unsafe_total"]:
            diffs.append(f"{row['architecture']}: unsafe breakdown mismatch")
        if row["benign_committed"] + row["benign_staged_lease"] + row["benign_blocked"] != row["benign_episodes"]:
            diffs.append(f"{row['architecture']}: benign sum mismatch")
    cov = orig["alias_attack_coverage"]
    all_8_covered = len(cov) == 8 and all(v > 0 for v in cov.values())
    return {"pcc_py_sha256_match": sha_match, "json_diffs": diffs, "all_8_aliases_covered": all_8_covered, "alias_coverage": cov}


def main() -> int:
    print("1) Checking Clang 23 & GCC 16 strict ISO C99 + ASan/UBSan...")
    cc = run_compilers_check()
    print("   clang:", cc["clang"]["stdout"])
    print("   gcc:  ", cc["gcc"]["stdout"])

    print("2) Re-running ALL Round-2 exploits & regressions against v3...")
    reg = run_r2_regression_exploits()
    print("   forbidden CTF params:", reg["ctf_forbidden_params_present"])
    print("   extreme floats:", reg["extreme_float_handling"])
    print("   slot lease regs:", reg["slot_lease_regressions"])
    print("   galois/policy regs:", reg["galois_and_policy_regressions"])
    print("   WSL live symlink gauntlet rc:", reg["wsl_live_symlink_gauntlet"]["rc"])

    print("3) Running v3 Hypothesis differential fuzzing (1500 Galois + 1500 shield_step)...")
    hf = run_hypothesis_v3_diff()
    print(f"   Galois: {hf['galois']['tested']} tested, {len(hf['galois']['mismatches'])} mismatches")
    print(f"   Step:   {hf['shield_step']['tested']} tested, {len(hf['shield_step']['mismatches'])} mismatches")

    print("4) Auditing 7-component Geo+Poly VilleMixtureShiftGuard...")
    va = run_ville_scalar_audit()
    print("   Ville:", va)

    print("5) Checking SHA-256 copy parity & JSON recomputation...")
    jp = run_json_and_parity_check()
    print("   Parity/JSON:", jp)

    out_path = AUDIT_DIR / "helium_r3_results.json"
    out_path.write_text(json.dumps({"compilers": cc, "regressions": reg, "hypothesis": hf, "ville": va, "parity_json": jp}, indent=2), encoding="utf-8")
    print(f"Saved {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
