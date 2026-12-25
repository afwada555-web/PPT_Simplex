#!/usr/bin/env python3
r"""sigma_E1_2cut_delta_summary.py — symbolic organization of the E1-2|2
δ-family drop structure.

For each rational V (2-factor base, 3-factor, and the sigma_margin_scan
winner) and each 2|2 cut, the singular locus of the 1-parameter admissible
family M(δ,·) is the vanishing set of the gcd of the 9×9 minors of the
membership pencil N.  This gcd is univariate, so its roots are exactly the
δ with rank N(δ) < 9 (Bézout; pre:common-zero (i)).  This script factors
the gcd over Q and reports, for every root, the exact kernel-inclusion
outcome rank[N; M211] = rank N (⇔ the admissible product at that δ has
vanishing [2,1,1] component).

Empirical structure (see sigma_E1_2cut_delta_summary.json):
  * the drop locus of each family factors into TWO linear factors over Q;
  * every root gives rank[N;M211] = rank N (kernel inclusion holds);
  * M(δ,1) is regular (gcd degree 0) except for the winner V on cut
    12|34, where it shares M(δ,0)'s locus but keeps rank 9 (no kernel);
  * M(δ,0) always carries two genuine rank-8 drops (Schmidt rank-2
    admissible products), i.e. Claim A ("no admissible product of Schmidt
    rank ≥ 2") is false and the direct kernel inclusion is what holds.

This is the symbolic counterpart of the numeric per-δ checks in
sigma_E1_2cut.py; it is deterministic (no random minor selection) because
the 1-parameter gcd needs only a fixed set of sample points.

Usage::

    PYTHONPATH=. python3 -m tools.numerics.sigma_E1_2cut_delta_summary
"""
from __future__ import annotations

import json
import os

import numpy as np
import sympy as sp

from tools.numerics.sigma_E1_2cut import (_stacker, _ent, _minor_gcd,
                                          p211_int, CUTS)
from tools.numerics.sigma_exact_counterexample import exact_pi, HD

d = sp.symbols("d")
SAMPLES = [sp.Rational(37, 100), sp.Rational(-7, 10),
           sp.Rational(13, 5), sp.Rational(1, 3)]
FAMILIES = {
    "M(d,1)": lambda: [[1, 1, 0], [-1, d, 0], [0, 0, 1]],
    "M(d,0)": lambda: [[1, 1, 0], [-1, d, 0], [0, 0, 0]],
}
VARIANTS = [("base", {}),
            ("3factor", {"three_factor": True}),
            ("winner", {"third_spec": "0231:1/2"})]


def _drop_check(build, tmpl_fn, r):
    tmpl = tmpl_fn()
    M = [[tmpl[i][j].subs(d, r) if hasattr(tmpl[i][j], "subs") else tmpl[i][j]
          for j in range(3)] for i in range(3)]
    Nr, Mr = build(_ent(M))
    rN = int(Nr.rank())
    rT = int(Nr.col_join(Mr).rank())
    return rN, rT


def summarize() -> dict:
    P211, _ = p211_int()
    out = {"variants": {}, "all_ok": True}
    for vname, kw in VARIANTS:
        Pi_num, den = exact_pi(**kw)
        F = np.eye(HD, dtype=np.int64).astype(object) * den - Pi_num
        vrec = {"pi_denominator": den, "cuts": {}}
        for cname, (cut, comp) in CUTS.items():
            build = _stacker(F, P211, cut, comp)
            crec = {}
            for fname, tmpl_fn in FAMILIES.items():
                N, _M = build(_ent(tmpl_fn()))
                g = _minor_gcd(N, d, SAMPLES)
                _, facs = sp.factor_list(g.as_expr(), d)
                roots = []
                for f, _m in facs:
                    if sp.Poly(f, d).degree() == 0:
                        continue
                    for r in sp.Poly(f, d).all_roots():
                        rN, rT = _drop_check(build, tmpl_fn, r)
                        ok = rN == rT
                        out["all_ok"] = out["all_ok"] and ok
                        roots.append({"delta": str(r), "rankN": rN,
                                      "rankT": rT, "inclusion_ok": ok})
                poly = sp.prod([f ** m for f, m in facs]) if facs else sp.Integer(1)
                crec[fname] = {"gcd_degree": int(g.degree()),
                               "drop_locus": str(sp.factor(poly)),
                               "roots": roots}
            vrec["cuts"][cname] = crec
        out["variants"][vname] = vrec
    return out


def main() -> None:
    rep = summarize()
    for vname, vrec in rep["variants"].items():
        print(f"\n== V = {vname}  (den {vrec['pi_denominator']}) ==")
        for cname, crec in vrec["cuts"].items():
            print(f"  cut {cname}:")
            for fname, frec in crec.items():
                if frec["gcd_degree"] == 0:
                    print(f"    {fname}: regular (no drop)")
                    continue
                print(f"    {fname}: locus {frec['drop_locus']}")
                for rr in frec["roots"]:
                    tag = "OK" if rr["inclusion_ok"] else "FAIL"
                    print(f"        δ={rr['delta']}: "
                          f"rankN={rr['rankN']} rank[N;M211]={rr['rankT']}  {tag}")
    print(f"\nE1-2|2 δ-family kernel inclusion: "
          f"{'ALL OK' if rep['all_ok'] else 'FAILED'}")
    path = os.path.join(os.path.dirname(__file__),
                        "sigma_E1_2cut_delta_summary.json")
    with open(path, "w") as f:
        json.dump(rep, f, indent=2)
    print(f"-> {path}")


if __name__ == "__main__":
    main()
