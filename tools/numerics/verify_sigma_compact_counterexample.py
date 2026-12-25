#!/usr/bin/env python3
"""Verify the compact full-PPT counterexample using exact arithmetic only."""

from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path

import numpy as np

from tools.numerics.sigma_exact_counterexample import (
    bareiss_pd,
    exact_pi,
    exact_slice,
    herm_basis_exact,
    mu_exact,
    p211_trace,
    pt_pair,
    real_embed,
    to_int_pair,
)


CERTIFICATE = Path(__file__).with_name("sigma_exact_counterexample_compact.json")


def main() -> None:
    cert = json.loads(CERTIFICATE.read_text())
    pi_num, pi_den = exact_pi(third_spec=cert["third_spec"])
    basis = herm_basis_exact()
    c0, slice_basis = exact_slice(pi_num, pi_den, basis)
    y = np.array([Fraction(x) for x in cert["slice_coordinates"]], dtype=object)
    coefficients = c0 + slice_basis @ y
    expected = np.array([Fraction(x) for x in cert["c_r"]], dtype=object)
    coefficients_match = bool(np.all(coefficients == expected))

    mu_re, mu_im = mu_exact(coefficients, basis)
    _, _, mu_denominator = to_int_pair(mu_re, mu_im)
    complement = np.eye(81, dtype=np.int64).astype(object) * pi_den - pi_num
    range_exact = bool(
        np.all(complement @ mu_re == 0) and np.all(complement @ mu_im == 0)
    )
    trace_one = sum(mu_re[i, i] for i in range(81)) == 1

    columns = cert["pivot_columns"]
    q_basis = pi_num[:, columns]
    compressed_re = q_basis.T @ mu_re @ q_basis
    compressed_im = q_basis.T @ mu_im @ q_basis
    int_re, int_im, compressed_denominator = to_int_pair(
        compressed_re, compressed_im
    )
    compressed_real = real_embed(int_re, int_im)
    compressed_pd = bareiss_pd(compressed_real)[0]
    basis_gram = q_basis.T @ q_basis
    basis_rank54 = bareiss_pd(basis_gram)[0]

    pt_pd = {}
    pt_denominators = {}
    pt_real_dimensions = {}
    for cut in cert["cuts"]:
        pt_re, pt_im = pt_pair(mu_re, mu_im, cut)
        int_re, int_im, pt_denominator = to_int_pair(pt_re, pt_im)
        pt_real = real_embed(int_re, int_im)
        pt_pd[cut] = bool(bareiss_pd(pt_real)[0])
        pt_denominators[cut] = pt_denominator
        pt_real_dimensions[cut] = pt_real.shape[0]

    w211 = p211_trace(mu_re)
    result = {
        "coefficients_match": coefficients_match,
        "range_exact": range_exact,
        "trace_one": bool(trace_one),
        "compressed_pd": bool(compressed_pd),
        "basis_rank54": bool(basis_rank54),
        "pt_pd": pt_pd,
        "w211": str(w211),
        "w211_matches": str(w211) == cert["w211"],
        "w211_positive": bool(w211 > 0),
        "cleared_denominators": {
            "mu": mu_denominator,
            "compressed": compressed_denominator,
            "partial_transposes": pt_denominators,
        },
        "matrix_dimensions": {
            "basis_gram": basis_gram.shape[0],
            "compressed_real": compressed_real.shape[0],
            "partial_transpose_real": pt_real_dimensions,
        },
        "positive_pivot_counts": {
            "basis_gram": basis_gram.shape[0] if basis_rank54 else 0,
            "compressed_real": compressed_real.shape[0] if compressed_pd else 0,
            "partial_transpose_real": {
                cut: pt_real_dimensions[cut] if pt_pd[cut] else 0
                for cut in cert["cuts"]
            },
        },
    }
    print(json.dumps(result, indent=2))

    scalar_checks = [
        result["coefficients_match"],
        result["range_exact"],
        result["trace_one"],
        result["compressed_pd"],
        result["basis_rank54"],
        result["w211_matches"],
        result["w211_positive"],
    ]
    if not all(scalar_checks) or not all(pt_pd.values()):
        raise SystemExit("COMPACT EXACT CERTIFICATE FAILED")
    print("COMPACT EXACT CERTIFICATE VALID")


if __name__ == "__main__":
    main()
