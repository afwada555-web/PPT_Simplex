"""Witness pool construction utilities.

This module collects various ways of generating entanglement witnesses and
provides helpers for evaluating them on datasets.  The goal is to expose a
uniform interface that higher-level scripts can use to assemble a large pool
of candidate witnesses and perform set cover style selection.
"""
from __future__ import annotations

from dataclasses import dataclass
import json
import random
from typing import Dict, Iterable, List, Sequence

try:  # Optional dependency
    import numpy as np  # type: ignore
except Exception:  # pragma: no cover - numpy may be unavailable
    np = None

try:  # Optional dependency
    from scipy.linalg import norm as scipy_norm  # type: ignore
except Exception:  # pragma: no cover - optional at runtime
    scipy_norm = None

from young_simplex.youngsym import linalg
from young_simplex.youngsym.baseline import estimate_beta, label_p_asym
from young_simplex.youngsym.dataset import Sample
from young_simplex.youngsym.linear_witness import train_linear_witness


@dataclass
class WitnessCandidate:
    """Container for a single witness candidate."""

    name: str
    params: Dict[str, object]
    W: np.ndarray


def _hermitian_part(mat):
    if np is not None:
        arr = np.asarray(mat, dtype=complex)
        return 0.5 * (arr + arr.conj().T)
    # Python lists
    conj_t = linalg.dagger(mat)
    half = linalg.mat_scalar_mul(linalg.mat_add(mat, conj_t), 0.5)
    return half


def is_hermitian(W, tol: float = 1e-9) -> bool:
    """Return ``True`` if ``W`` is Hermitian up to ``tol``."""

    if np is not None:
        return np.allclose(W, np.asarray(W).conj().T, atol=tol)
    for i, row in enumerate(W):
        for j, val in enumerate(row):
            if abs(val - W[j][i].conjugate()) > tol:
                return False
    return True


def normalize_witness(W):
    """Return Hermitian, Frobenius-normalised witness."""

    W = _hermitian_part(W)
    if np is not None:
        if scipy_norm is not None:
            frob = float(scipy_norm(W, ord="fro"))
        else:
            frob = float(np.linalg.norm(W))
        return W / frob if frob > 0 else W

    frob = 0.0
    for row in W:
        for val in row:
            frob += (val.real ** 2 + val.imag ** 2)
    frob = frob**0.5
    if frob > 0:
        return linalg.mat_scalar_mul(W, 1.0 / frob)
    return W


def detect(W, rho, tol: float = 1e-9) -> bool:
    """Return ``True`` when ``Tr(W rho) < -tol``."""

    if np is not None:
        value = float(np.real(np.trace(np.asarray(W) @ np.asarray(rho))))
    else:
        value = float(linalg.real_if_close(linalg.scalar_trace_product(W, rho)))
    return value < -tol


def score_witness(
    W,
    targets: Sequence[np.ndarray],
    guards: Sequence[np.ndarray],
    tol: float = 1e-9,
) -> dict:
    """Compute detection rates and index lists for a witness."""

    detected_target_indices: List[int] = []
    detected_guard_indices: List[int] = []

    for idx, rho in enumerate(targets):
        if detect(W, rho, tol=tol):
            detected_target_indices.append(idx)

    for idx, rho in enumerate(guards):
        if detect(W, rho, tol=tol):
            detected_guard_indices.append(idx)

    tpr = len(detected_target_indices) / len(targets) if targets else 0.0
    fpr = len(detected_guard_indices) / len(guards) if guards else 0.0

    return {
        "tpr": tpr,
        "fpr": fpr,
        "detected_target_indices": detected_target_indices,
        "detected_guard_indices": detected_guard_indices,
    }


def _as_matrix(rho):
    if np is not None:
        arr = np.asarray(rho, dtype=complex)
        return 0.5 * (arr + arr.conj().T)
    return _hermitian_part(rho)


def baseline_young_candidates(
    samples: Sequence[Sample],
    d: int,
    modes: Sequence[str] | None = None,
) -> List[WitnessCandidate]:
    """Construct baseline witnesses derived from ``p_asym`` thresholds."""

    modes = list(modes or ["max_bisep", "q95_bisep"])
    identity: object
    try:
        from young_simplex.youngsym.symmetry import young_projectors_numpy

        pi_sym, pi_mix, pi_asym = young_projectors_numpy(d)
    except Exception:
        from young_simplex.youngsym.symmetry import (
            antisymmetric_projector,
            mixed_projector,
            symmetric_projector,
        )

        pi_sym = symmetric_projector(d)
        pi_mix = mixed_projector(d)
        pi_asym = antisymmetric_projector(d)

    dim = len(pi_sym)
    identity = linalg.eye(dim)
    if np is not None:
        identity = np.eye(dim, dtype=complex)

    grouped = label_p_asym(samples)
    candidates: List[WitnessCandidate] = []

    for mode in modes:
        beta = estimate_beta(grouped, mode)
        if np is not None:
            W = normalize_witness(beta * identity - pi_asym)
        else:
            W = normalize_witness(
                linalg.mat_add(linalg.mat_scalar_mul(identity, beta), linalg.mat_scalar_mul(pi_asym, -1.0))
            )
        params = {"beta_mode": mode, "beta": beta}
        candidates.append(WitnessCandidate(name=f"baseline_{mode}", params=params, W=W))

    # Simple antisymmetric projector witness (sign chosen to align with detect rule)
    if np is not None:
        W_asym = normalize_witness(-pi_asym)
    else:
        W_asym = normalize_witness(linalg.mat_scalar_mul(pi_asym, -1.0))
    candidates.append(
        WitnessCandidate(name="projector_asym", params={"type": "projector"}, W=W_asym)
    )

    return candidates


def linear_witness_candidates(
    samples: Sequence[Sample],
    d: int,
    feature_names: Sequence[str] | None = None,
) -> List[WitnessCandidate]:
    """Train linear witnesses on symmetry sector probabilities."""

    feature_names = list(feature_names or ["p_sym", "p_mix", "p_asym"])
    weights = train_linear_witness(samples, feature_names)

    try:
        from young_simplex.youngsym.symmetry import young_projectors_numpy

        pi_sym, pi_mix, pi_asym = young_projectors_numpy(d)
    except Exception:
        from young_simplex.youngsym.symmetry import (
            antisymmetric_projector,
            mixed_projector,
            symmetric_projector,
        )

        pi_sym = symmetric_projector(d)
        pi_mix = mixed_projector(d)
        pi_asym = antisymmetric_projector(d)

    projectors = [pi_sym, pi_mix, pi_asym]
    dim = len(pi_sym)
    identity = linalg.eye(dim)
    if np is not None:
        identity = np.eye(dim, dtype=complex)

    # train_linear_witness returns weights + bias
    if np is not None:
        W = np.zeros_like(identity, dtype=complex)
        for weight, projector in zip(weights[:-1], projectors):
            W += float(weight) * projector
        W += float(weights[-1]) * identity
    else:
        W = linalg.zeros(dim, dim)
        for weight, projector in zip(weights[:-1], projectors):
            W = linalg.mat_add(W, linalg.mat_scalar_mul(projector, float(weight)))
        W = linalg.mat_add(W, linalg.mat_scalar_mul(identity, float(weights[-1])))

    # Negate to match detect convention (train detects with positive score)
    W = normalize_witness(-W)
    params = {"feature_names": feature_names, "weights": json.loads(json.dumps(list(map(float, weights))))}
    return [WitnessCandidate(name="linear_witness", params=params, W=W)]


def edge_witness_candidates(
    targets: Sequence[Sample],
    edge_per_label: int = 3,
    tol: float = 1e-10,
) -> List[WitnessCandidate]:
    """Build edge witnesses from a subset of target states."""

    candidates: List[WitnessCandidate] = []
    try:
        from young_simplex.youngsym.edge_witness import build_edge_witness
    except Exception as exc:  # pragma: no cover - optional dependency
        raise ImportError("Edge witness construction unavailable") from exc

    grouped: Dict[str, List[Sample]] = {}
    for sample in targets:
        grouped.setdefault(sample.label, []).append(sample)

    rng = random.Random(0)
    for label, samples in grouped.items():
        subset = samples[:]
        rng.shuffle(subset)
        for idx, sample in enumerate(subset[:edge_per_label]):
            W_list = build_edge_witness(sample.rho, tol=tol)
            W = normalize_witness(_as_matrix(W_list))
            params = {"label": label, "seed_index": idx}
            candidates.append(
                WitnessCandidate(name=f"edge_{label}_{idx}", params=params, W=W)
            )
    return candidates


def optional_young_edge_candidates(
    targets: Sequence[Sample],
    d: int,
    edge_per_label: int = 3,
    tol: float = 1e-10,
) -> List[WitnessCandidate]:
    """Optional Young-constrained edge witnesses if implementation is available."""

    try:
        from young_simplex.youngsym.edge_witness import build_young_constrained_edge_witness
        from young_simplex.youngsym.symmetry import young_projectors_numpy
    except Exception:
        return []

    pi_sym, pi_mix, pi_asym = young_projectors_numpy(d)
    young_projectors = {"sym": pi_sym, "mix": pi_mix, "asym": pi_asym}

    candidates: List[WitnessCandidate] = []
    rng = random.Random(1)
    grouped: Dict[str, List[Sample]] = {}
    for sample in targets:
        grouped.setdefault(sample.label, []).append(sample)

    for label, samples in grouped.items():
        subset = samples[:]
        rng.shuffle(subset)
        for idx, sample in enumerate(subset[:edge_per_label]):
            W_list, eps = build_young_constrained_edge_witness(
                sample.rho, young_projectors=young_projectors, tol=tol
            )
            W = normalize_witness(_as_matrix(W_list))
            params = {"label": label, "seed_index": idx, "epsilons": eps}
            candidates.append(
                WitnessCandidate(name=f"edge_young_{label}_{idx}", params=params, W=W)
            )
    return candidates


def build_witness_pool(
    samples: Sequence[Sample],
    d: int,
    edge_per_label: int = 3,
    include_young_edge: bool = True,
) -> List[WitnessCandidate]:
    """Collect witnesses from all available factories."""

    candidates: List[WitnessCandidate] = []

    candidates.extend(baseline_young_candidates(samples, d))

    try:
        candidates.extend(linear_witness_candidates(samples, d))
    except Exception:
        # gracefully skip linear witness if optimisation is unavailable
        pass

    targets = [s for s in samples if s.label not in {"separable", "biseparable"}]
    try:
        candidates.extend(edge_witness_candidates(targets, edge_per_label=edge_per_label))
        if include_young_edge:
            candidates.extend(
                optional_young_edge_candidates(targets, d, edge_per_label=edge_per_label)
            )
    except ImportError:
        pass

    # Ensure Hermitian normalisation
    return [WitnessCandidate(c.name, c.params, normalize_witness(c.W)) for c in candidates]
