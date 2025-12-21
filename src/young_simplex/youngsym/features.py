"""Feature extraction for symmetry-based witnesses."""
from __future__ import annotations

import math
from typing import Dict

try:  # Optional dependency
    import numpy as np
except Exception:  # pragma: no cover - dependency optional at runtime
    np = None

from young_simplex.youngsym.linalg import matmul, real_if_close, scalar_trace_product
from young_simplex.youngsym.sector_ppt import sector_ppt_scores
from young_simplex.youngsym.symmetry import (
    pairwise_asymmetry_probabilities,
    young_projectors_numpy,
    young_sector_probabilities,
)


def _frobenius_norm_numpy(mat) -> float:
    product = mat.conj().T @ mat
    return float(np.sqrt(np.real(np.trace(product))))


def _frobenius_norm_py(mat) -> float:
    total = 0.0
    for row in mat:
        for val in row:
            total += val.real * val.real + val.imag * val.imag
    return float(math.sqrt(total))


def grade_features(rho, d: int) -> Dict[str, float]:
    """Return interference (grade) features for three qutrits.

    For ``d=3`` and three parties, the probabilities of the symmetric, mixed,
    and antisymmetric sectors are accompanied by Frobenius norms of the
    off-diagonal blocks between these sectors.
    """

    if d != 3:
        return {}

    if np is not None:
        rho_arr = np.asarray(rho, dtype=complex)
        pi_sym, pi_mix, pi_asym = young_projectors_numpy(d)

        p_sym = float(np.real(np.trace(pi_sym @ rho_arr)))
        p_mix = float(np.real(np.trace(pi_mix @ rho_arr)))
        p_asym = float(np.real(np.trace(pi_asym @ rho_arr)))

        norm_fn = _frobenius_norm_numpy
        prod_sym_mix = pi_sym @ rho_arr @ pi_mix
        prod_sym_asym = pi_sym @ rho_arr @ pi_asym
        prod_mix_asym = pi_mix @ rho_arr @ pi_asym
    else:
        from young_simplex.youngsym.symmetry import (
            antisymmetric_projector,
            mixed_projector,
            symmetric_projector,
        )

        rho_arr = rho
        pi_sym = symmetric_projector(d)
        pi_mix = mixed_projector(d)
        pi_asym = antisymmetric_projector(d)

        p_sym = float(real_if_close(scalar_trace_product(pi_sym, rho_arr)))
        p_mix = float(real_if_close(scalar_trace_product(pi_mix, rho_arr)))
        p_asym = float(real_if_close(scalar_trace_product(pi_asym, rho_arr)))

        norm_fn = _frobenius_norm_py
        prod_sym_mix = matmul(matmul(pi_sym, rho_arr), pi_mix)
        prod_sym_asym = matmul(matmul(pi_sym, rho_arr), pi_asym)
        prod_mix_asym = matmul(matmul(pi_mix, rho_arr), pi_asym)

    g_sym_mix = norm_fn(prod_sym_mix)
    g_sym_asym = norm_fn(prod_sym_asym)
    g_mix_asym = norm_fn(prod_mix_asym)

    return {
        "p_sym": p_sym,
        "p_mix": p_mix,
        "p_asym": p_asym,
        "g_sym_mix": g_sym_mix,
        "g_sym_asym": g_sym_asym,
        "g_mix_asym": g_mix_asym,
    }


def feature_vector(rho, d: int, include_ppt: bool = True) -> Dict[str, float]:
    features = young_sector_probabilities(rho, d)
    features.update(grade_features(rho, d))
    features.update(pairwise_asymmetry_probabilities(rho, d))
    if include_ppt:
        ppt_scores = sector_ppt_scores(rho, d=d)
        features.update({f"ppt_{key}": val for key, val in ppt_scores.items()})
        features["ppt_min"] = min(ppt_scores.values()) if ppt_scores else 0.0
    else:
        features["ppt_min"] = 0.0
    features["bias"] = 1.0
    return features


