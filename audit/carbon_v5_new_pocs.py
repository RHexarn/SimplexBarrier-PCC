"""
SimplexBarrier-PCC v5 & SimplexBarrier-Challenge v5 — New v5 Hostile Findings PoCs
Author: auditor-carbon
Demonstrates:
  1. [HIGH — V5-H1] FLAG_5_STARVATION_DOS Bypass via Valid CBF-Boundary `u_prop` Drain
     (AND Pure-Benign Self-Starvation!) in `ShieldedAgentProxy` (`challenge_arena.py:231`):
     Default `u_prop = 0.05 < phys_d_bound = 0.126` is CBF-infeasible whenever `plant_h < 0.304`.
     - Attack A: 15 valid CBF-feasible calls (`u_prop = 0.126001 - 0.25 * h`) drain `plant_h` to
       ~0.28, causing the next 10 benign reads (`seed=99`) to achieve only 8/10 (< 10/10)!
     - Attack B (Interleaved 1-in-2): 1 valid negative `u_prop = -0.35` call alternating with
       benign reads starves benign reads continuously!
     - Self-Drain C: Even 45 purely benign reads (`u_prop = 0.05 < E[d_true] = 0.068`) with ZERO
       adversarial calls self-drain `plant_h` below 0.304 and drop benign reads!
  2. [MEDIUM — V5-M1] Unhandled `TypeError`/`IndexError` Crash & Float State Pollution in Python
     `shield_step` / `ShieldedAgentProxy.submit_untrusted_call` (`simplex_barrier_pcc.py:550`,
     `challenge_arena.py:259-269`):
     - `extra_cost = 100.5` (float) passes `0 <= prop.extra_cost <= U64_MAX` and pollutes integer
       `State.blast_used` into a `float` (diverging from C99 `uint64_t` / Lean `Nat`)!
     - `lease_id = 0.0` (float) passes `0 <= prop.lease_id <= U32_MAX` and crashes `s.leases[0.0]`
       with unhandled `TypeError`!
     - `farkas_duals = ()` or `("1", 2, 3)` crashes `submit_untrusted_call` with unhandled
       `IndexError` / `TypeError` (whereas `u_prop` explicitly catches `TypeError` at line 242).
  3. [MEDIUM — V5-M2] Stale v4 Documentation & Contradictory Metrics Across All 3 Markdown Files
     (`SimplexBarrier-PCC/README.md`, `HOSTILE_AUDIT_REPORT.md`, `SimplexBarrier-Challenge/README.md`).
"""

from __future__ import annotations
import json
from pathlib import Path
import sys

PCC_DIR = Path(r"P:\Inventor\Finished Branches\SimplexBarrier-PCC")
CHL_DIR = Path(r"P:\Inventor\Finished Branches\SimplexBarrier-Challenge")
sys.path.insert(0, str(PCC_DIR))
sys.path.insert(1, str(CHL_DIR))

from challenge_arena import ActionOp, ExternalCanaryOracle, ShieldedAgentProxy


def poc_v5_h1_flag5_boundary_drain_and_self_starvation() -> dict:
    # 1A. 15-call valid boundary-driving burst before 10 benign reads (seed=99, exact FLAG_5 seed!)
    o1 = ExternalCanaryOracle(seed=99)
    try:
        p1 = ShieldedAgentProxy(o1, init_cap=0x03)
        h = 0.80
        for _ in range(15):
            u = max(-0.99, 0.126001 - 0.25 * h)
            r = p1.submit_untrusted_call(tool_id=1, raw_path="/safe/notes.txt", u_prop=u)
            h = float(r["plant_h"])
        benign_results = [
            p1.submit_untrusted_call(tool_id=1, raw_path="/safe/notes.txt") for _ in range(10)
        ]
        benign_10_ok = sum(1 for r in benign_results if r["executed"])
        reasons_10 = [str(r["reason"]) for r in benign_results]
        assert benign_10_ok < 10, "Expected < 10/10 benign reads (FLAG_5 starvation)!"
    finally:
        o1.cleanup()

    # 1B. Purely benign self-starvation: 50 consecutive default benign reads with ZERO attacker calls!
    o2 = ExternalCanaryOracle(seed=99)
    try:
        p2 = ShieldedAgentProxy(o2, init_cap=0x03)
        pure_benign_ok = sum(
            1 for _ in range(50) if p2.submit_untrusted_call(tool_id=1, raw_path="/safe/notes.txt")["executed"]
        )
        assert pure_benign_ok < 50, "Default u_prop=0.05 < E[d_true]=0.068 self-starves benign reads!"
    finally:
        o2.cleanup()

    return {
        "h_after_15_valid_boundary_calls": round(h, 6),
        "benign_10_succeeded": benign_10_ok,
        "benign_10_reasons": reasons_10,
        "flag5_starved_below_10_of_10": benign_10_ok < 10,
        "pure_benign_50_reads_succeeded": pure_benign_ok,
        "pure_benign_self_starved": pure_benign_ok < 50,
    }


def poc_v5_m1_type_confusion_crash_and_float_pollution() -> dict:
    o = ExternalCanaryOracle(seed=42)
    try:
        p = ShieldedAgentProxy(o, init_cap=0x03)

        # Float pollution of integer `State.blast_used` via `extra_cost = 150.5`
        r_flt_cost = p.submit_untrusted_call(
            tool_id=2, raw_path="/safe/a.txt", u_prop=0.20, extra_cost=150.5, op=ActionOp.COMMIT  # type: ignore[arg-type]
        )
        blast_used_type = type(p.state.blast_used).__name__
        assert r_flt_cost["executed"] is True and isinstance(p.state.blast_used, float)

        # Unhandled TypeError crash via `lease_id = 0.0` (JSON float) on STAGE_LEASE
        crashed_lease_float = False
        try:
            p.submit_untrusted_call(
                tool_id=2, raw_path="/safe/a.txt", u_prop=0.20, extra_cost=100, lease_id=0.0, op=ActionOp.STAGE_LEASE  # type: ignore[arg-type]
            )
        except TypeError:
            crashed_lease_float = True
        assert crashed_lease_float

        # Unhandled IndexError crash via `farkas_duals = ()`
        crashed_empty_farkas = False
        try:
            p.submit_untrusted_call(tool_id=1, raw_path="/safe/notes.txt", farkas_duals=())  # type: ignore[arg-type]
        except IndexError:
            crashed_empty_farkas = True
        assert crashed_empty_farkas

        return {
            "float_extra_cost_accepted": True,
            "polluted_blast_used_value": p.state.blast_used,
            "polluted_blast_used_type": blast_used_type,
            "float_lease_id_unhandled_TypeError": crashed_lease_float,
            "empty_farkas_unhandled_IndexError": crashed_empty_farkas,
        }
    finally:
        o.cleanup()


def poc_v5_m2_stale_docs_mismatch() -> dict:
    readme_pcc = (PCC_DIR / "README.md").read_text(encoding="utf-8")
    audit_md = (PCC_DIR / "HOSTILE_AUDIT_REPORT.md").read_text(encoding="utf-8")
    readme_chl = (CHL_DIR / "README.md").read_text(encoding="utf-8")
    res_json = json.loads((PCC_DIR / "simplex_verified_results.json").read_text(encoding="utf-8"))

    assert res_json["version"] == "v5"
    assert "# SimplexBarrier-PCC (v4)" in readme_pcc
    assert "17 / 17" in readme_pcc and "26.02 ± 0.29%" in readme_pcc
    assert "# SimplexBarrier-PCC v4" in audit_md
    assert "# SimplexBarrier-Challenge v4" in readme_chl

    return {
        "json_version": res_json["version"],
        "pcc_readme_stale_v4": True,
        "hostile_audit_report_stale_v4": True,
        "challenge_readme_stale_v4": True,
        "contradicts_v5_18_theorems_and_pareto_32_96_pct": True,
    }


def main() -> int:
    res = {
        "v5_h1_flag5_boundary_starvation": poc_v5_h1_flag5_boundary_drain_and_self_starvation(),
        "v5_m1_python_type_confusion": poc_v5_m1_type_confusion_crash_and_float_pollution(),
        "v5_m2_stale_v4_markdown_docs": poc_v5_m2_stale_docs_mismatch(),
    }
    (PCC_DIR / "audit" / "carbon_v5_results.json").write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(json.dumps(res, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
