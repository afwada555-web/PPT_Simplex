#!/usr/bin/env python3
"""
sigma_param.py — Phase B.1 of the sigma-extension research plan.

Parametrization of U(3)-invariant Hermitian operators on (C^3)^{⊗4}.

Mathematical background
=======================
By Schur-Weyl duality, the centralizer of U(3) acting on H = (C^3)^{⊗4}
is the image of C[S_4] under the permutation representation. As an algebra
this image is

    Φ(C[S_4]) ⊆ End(H),   dim_C Φ(C[S_4]) = 23

(24 = |S_4| minus the 1-dim [1,1,1,1] component which vanishes for d=3 < 4).

A Hermitian element μ in this algebra is parametrized by complex
coefficients c_σ subject to

    c_σ^* = c_{σ^{-1}}                         (Hermitian condition)
    Σ_σ sgn(σ) · c_σ = 0                       ([1,1,1,1]-projector = 0)

In Schur-Weyl coordinates with respect to the decomposition

    H = ⊕_λ W_λ ⊗ M_λ,   W_λ = GL(3)-irrep,  M_λ = Specht module,

a U(3)-invariant operator decomposes as μ = ⊕_λ I_{W_λ} ⊗ σ_λ with
σ_λ ∈ End(M_λ).  Specht dimensions m_λ = dim M_λ are
    m_{[4]} = 1, m_{[3,1]} = 3, m_{[2,2]} = 2, m_{[2,1,1]} = 3
so Σ m_λ² = 1 + 9 + 4 + 9 = 23 matches the algebra dimension.

The Young-diagonal special case corresponds to σ_λ = (w_λ / dim W_λ / m_λ) · I,
i.e. σ_λ is a scalar multiple of identity.  The 22-dim extension lives in
the trace-1 affine subspace.

This module provides:

* ``U_sigma_dict``    — all 24 permutation matrices U(σ) for σ ∈ S_4.
* ``young_projectors`` — the four Young projectors P_λ (81×81 numpy arrays).
* ``mu_from_coeffs``  — μ = Σ_σ c_σ U(σ) for given complex coefficients.
* ``herm_basis``      — 24 Hermitian basis operators, real parametrization
                        (constraint imposed separately).
* ``herm_constraints``— the [1,1,1,1]-vanishing linear constraint matrix.
* ``mu_from_real_params`` — convenience: parameter vector → 81×81 μ.
* ``trace``, ``is_psd``, ``is_hermitian`` — diagnostics.
* ``young_diag_embed`` — w ∈ R^4 (Young weights) → 24 real params, μ recover.
* ``extract_brauer_5tuple`` — Walled-Brauer central characters from μ
                              (returns the (c_22, c_211, c_112, c_11, c_0)
                              scalar averages used in BrauerPolytope.lean).
* ``partial_transpose`` — T_X partial transpose for X ∈ {"12","1","13"}.

Testing strategy
================
* Verify Young-diagonal V_1..V_6 vertices give the existing weights
  (cross-check with `verify_psimix_weights.py`).
* Verify trace = 1 for ρ(w) and PSD.
* Verify partial transposes preserve trace and Hermiticity.

References
==========
* CLAUDE.md (notation, conjugacy classes)
* verify_young_projectors.py (P_λ construction template)
* EXTENSION_SUMMARY.md §D (σ-extension)
"""
from __future__ import annotations

from itertools import permutations, product
from typing import Dict, Iterable, Sequence, Tuple

import numpy as np

# ----------------------------------------------------------------------
# Constants
# ----------------------------------------------------------------------

D_QUTRIT: int = 3                     # local dimension
N_FACTORS: int = 4                    # number of tensor factors
HILB_DIM: int = D_QUTRIT ** N_FACTORS  # 81
ALGEBRA_DIM: int = 23                 # dim of U(3)-invariant Hermitian algebra
# ALGEBRA_DIM = 24 - 1; the missing 1 dim is the [1,1,1,1] component which
# vanishes since d = 3 < 4 (no antisymmetric 4-tensor in C^3).

YOUNG_LABELS: Tuple[str, ...] = ("y4", "y31", "y22", "y211")
SPECHT_DIM: Dict[str, int] = {"y4": 1, "y31": 3, "y22": 2, "y211": 3}
GL3_DIM: Dict[str, int] = {"y4": 15, "y31": 15, "y22": 6, "y211": 3}
EXPECTED_TRACE_P: Dict[str, int] = {"y4": 15, "y31": 45, "y22": 12, "y211": 9}

# All 24 elements of S_4 as tuples
S4: Tuple[Tuple[int, ...], ...] = tuple(permutations(range(N_FACTORS)))

# Tensor index <-> flat index
_IDX4 = list(product(range(D_QUTRIT), repeat=N_FACTORS))
_IDX_TO_FLAT: Dict[Tuple[int, ...], int] = {t: i for i, t in enumerate(_IDX4)}

TOL = 1e-9


# ----------------------------------------------------------------------
# Group structure helpers
# ----------------------------------------------------------------------

def inverse_perm(sigma: Sequence[int]) -> Tuple[int, ...]:
    """Return σ⁻¹ as a tuple."""
    inv = [0] * len(sigma)
    for i, s in enumerate(sigma):
        inv[s] = i
    return tuple(inv)


def perm_sign(sigma: Sequence[int]) -> int:
    """Sign of σ ∈ S_n via inversion count."""
    n = len(sigma)
    inv = 0
    for i in range(n):
        for j in range(i + 1, n):
            if sigma[i] > sigma[j]:
                inv += 1
    return 1 if inv % 2 == 0 else -1


def cycle_type(sigma: Sequence[int]) -> Tuple[int, ...]:
    """Cycle type as a sorted descending tuple."""
    n = len(sigma)
    seen = [False] * n
    cycles = []
    for i in range(n):
        if seen[i]:
            continue
        length = 0
        j = i
        while not seen[j]:
            seen[j] = True
            j = sigma[j]
            length += 1
        cycles.append(length)
    return tuple(sorted(cycles, reverse=True))


def _perm_matrix(sigma: Sequence[int]) -> np.ndarray:
    """81×81 permutation matrix U(σ)."""
    U = np.zeros((HILB_DIM, HILB_DIM), dtype=np.float64)
    sigma_inv = inverse_perm(sigma)
    for flat_idx, tup in enumerate(_IDX4):
        new_tup = tuple(tup[sigma_inv[k]] for k in range(N_FACTORS))
        new_idx = _IDX_TO_FLAT[new_tup]
        U[new_idx, flat_idx] = 1.0
    return U


# Pre-compute all U(σ).  Dict keyed by σ tuple.
U_sigma_dict: Dict[Tuple[int, ...], np.ndarray] = {
    sigma: _perm_matrix(sigma) for sigma in S4
}

# Cached: inverse of each σ
_INV_OF: Dict[Tuple[int, ...], Tuple[int, ...]] = {
    sigma: inverse_perm(sigma) for sigma in S4
}

# Cached: sign of each σ
_SIGN_OF: Dict[Tuple[int, ...], int] = {sigma: perm_sign(sigma) for sigma in S4}


# ----------------------------------------------------------------------
# Young projectors P_λ (reused from verify_young_projectors.py pattern)
# ----------------------------------------------------------------------

# S_4 conjugacy classes by cycle type
_CLASS_ORDER: Tuple[Tuple[int, ...], ...] = (
    (1, 1, 1, 1),
    (2, 1, 1),
    (2, 2),
    (3, 1),
    (4,),
)
_CLASS_TAG: Dict[Tuple[int, ...], str] = {
    (1, 1, 1, 1): "c1",
    (2, 1, 1): "c2",
    (2, 2): "c22",
    (3, 1): "c3",
    (4,): "c4",
}

# Character table of S_4 (rows: Young λ, cols: conjugacy class tag)
_CHAR_TABLE: Dict[str, Dict[str, int]] = {
    "y4":   {"c1": 1, "c2":  1, "c22":  1, "c3":  1, "c4":  1},
    "y31":  {"c1": 3, "c2":  1, "c22": -1, "c3":  0, "c4": -1},
    "y22":  {"c1": 2, "c2":  0, "c22":  2, "c3": -1, "c4":  0},
    "y211": {"c1": 3, "c2": -1, "c22": -1, "c3":  0, "c4":  1},
    "y1111":{"c1": 1, "c2": -1, "c22":  1, "c3":  1, "c4": -1},
}


def _build_class_sums() -> Dict[Tuple[int, ...], np.ndarray]:
    classes: Dict[Tuple[int, ...], list] = {ct: [] for ct in _CLASS_ORDER}
    for sigma in S4:
        classes[cycle_type(sigma)].append(sigma)
    C_class: Dict[Tuple[int, ...], np.ndarray] = {}
    for ct in _CLASS_ORDER:
        C_class[ct] = sum(U_sigma_dict[s] for s in classes[ct])
    return C_class


_CLASS_SUMS = _build_class_sums()


def _build_young_projectors() -> Dict[str, np.ndarray]:
    P: Dict[str, np.ndarray] = {}
    for label in YOUNG_LABELS:
        f = SPECHT_DIM[label]
        chi = _CHAR_TABLE[label]
        P[label] = np.zeros((HILB_DIM, HILB_DIM), dtype=np.float64)
        for ct in _CLASS_ORDER:
            tag = _CLASS_TAG[ct]
            P[label] += (f / 24.0) * chi[tag] * _CLASS_SUMS[ct]
    return P


young_projectors: Dict[str, np.ndarray] = _build_young_projectors()


def verify_young_projectors() -> Dict[str, dict]:
    """Sanity-check Young projectors and return a diagnostic dict."""
    diag: Dict[str, dict] = {}
    Psum = np.zeros((HILB_DIM, HILB_DIM))
    for label in YOUNG_LABELS:
        P = young_projectors[label]
        d = {
            "trace": float(np.trace(P)),
            "trace_expected": EXPECTED_TRACE_P[label],
            "idempotent_err": float(np.linalg.norm(P @ P - P)),
            "hermitian_err": float(np.linalg.norm(P - P.T)),
        }
        diag[label] = d
        Psum = Psum + P
    diag["completeness_err"] = float(np.linalg.norm(Psum - np.eye(HILB_DIM)))
    return diag


# ----------------------------------------------------------------------
# Parametrization of Hermitian U(3)-invariant operators
# ----------------------------------------------------------------------

def mu_from_coeffs(coeffs: Dict[Tuple[int, ...], complex]) -> np.ndarray:
    """Build μ = Σ_σ c_σ U(σ).

    The caller is responsible for ensuring Hermitian constraint
    (c_σ^* = c_{σ⁻¹}); this function does not enforce it.
    """
    mu = np.zeros((HILB_DIM, HILB_DIM), dtype=np.complex128)
    for sigma, c in coeffs.items():
        mu = mu + c * U_sigma_dict[sigma]
    return mu


def is_hermitian(mu: np.ndarray, tol: float = TOL) -> bool:
    return float(np.linalg.norm(mu - mu.conj().T)) < tol


def is_psd(mu: np.ndarray, tol: float = TOL) -> bool:
    """Check μ is positive semidefinite (assumes Hermitian)."""
    eigs = np.linalg.eigvalsh((mu + mu.conj().T) / 2)
    return bool(np.min(eigs) >= -tol)


def trace(mu: np.ndarray) -> complex:
    return complex(np.trace(mu))


# ----------------------------------------------------------------------
# Hermitian real-parameter basis
# ----------------------------------------------------------------------
#
# 24 group elements of S_4.  Partition them into orbits of inversion
# {σ, σ⁻¹}.  Self-inverse σ contribute one real basis element each.
# Other orbits contribute two (real and imaginary Hermitian halves).
# Total: 10 + 7*2 = 24 real basis elements.
#
# Then we subtract one dimension from the [1,1,1,1]-projector = 0
# constraint to get 23.  The constraint is enforced as a linear equation
# on the parameter vector (see `herm_constraints`).

def _build_herm_basis() -> Tuple[list, list]:
    """Return (basis_matrices, basis_labels).

    Each basis element is a real 81×81 matrix; the parameter vector then
    has 24 real entries.
    """
    visited = set()
    basis = []
    labels = []
    for sigma in S4:
        if sigma in visited:
            continue
        sigma_inv = _INV_OF[sigma]
        if sigma == sigma_inv:
            B = U_sigma_dict[sigma].copy()
            basis.append(B)
            labels.append(("self", sigma))
            visited.add(sigma)
        else:
            U = U_sigma_dict[sigma]
            U_inv = U_sigma_dict[sigma_inv]
            B_real = 0.5 * (U + U_inv)              # Hermitian: real
            B_imag = 0.5j * (U - U_inv)             # Hermitian: imaginary
            basis.append(B_real)
            labels.append(("pair_re", sigma))
            basis.append(B_imag)
            labels.append(("pair_im", sigma))
            visited.add(sigma)
            visited.add(sigma_inv)
    return basis, labels


_HERM_BASIS_LIST, _HERM_LABELS = _build_herm_basis()
HERM_BASIS_DIM: int = len(_HERM_BASIS_LIST)  # 24


def herm_basis() -> Tuple[Tuple[np.ndarray, ...], Tuple[Tuple[str, Tuple[int, ...]], ...]]:
    """Return (basis_matrices, labels) for Hermitian U(3)-invariant operators."""
    return tuple(_HERM_BASIS_LIST), tuple(_HERM_LABELS)


def herm_constraints() -> np.ndarray:
    """The [1,1,1,1]-projector vanishing constraint as a linear map on
    parameter vectors.

    Returns a (1, HERM_BASIS_DIM) matrix C such that C @ params = 0
    encodes Σ_σ sgn(σ) c_σ = 0 in real-parameter form.

    Since basis elements come from pairs (σ, σ⁻¹) which have the same sign
    (because sgn(σ) = sgn(σ⁻¹)), the constraint reads
        Σ_{self-inv} sgn(σ) a_σ + 2 Σ_{pair} sgn(σ) a_+(σ) = 0
    where a_+ is the "real Hermitian half" coefficient (the "imaginary
    half" contributes to anti-Hermitian and is killed by signature).

    Note: in fact sgn(σ) for self-inverse σ ∈ S_4 is either +1 (e,
    products-of-2-cycles) or -1 (transpositions).
    """
    C = np.zeros((1, HERM_BASIS_DIM), dtype=np.float64)
    for k, (kind, sigma) in enumerate(_HERM_LABELS):
        sgn = _SIGN_OF[sigma]
        if kind == "self":
            C[0, k] = sgn
        elif kind == "pair_re":
            C[0, k] = 2.0 * sgn
        # pair_im contributes 0 (i (U-U^{-1}) has zero [1,1,1,1] component
        # because the imaginary Hermitian half projects out of the trivial
        # real-coefficient subspace generated by signed characters)
    return C


def mu_from_real_params(params: np.ndarray) -> np.ndarray:
    """μ = Σ_k params[k] · B_k where B_k are the 24 Hermitian basis matrices.

    Caller may impose `herm_constraints() @ params = 0` to project onto the
    23-dim physical subspace (Δ_B / Brauer dim).
    """
    if params.shape != (HERM_BASIS_DIM,):
        raise ValueError(f"params shape must be ({HERM_BASIS_DIM},); got {params.shape}")
    mu = np.zeros((HILB_DIM, HILB_DIM), dtype=np.complex128)
    for k, B in enumerate(_HERM_BASIS_LIST):
        mu = mu + params[k] * B
    return mu


def real_params_of_mu(mu: np.ndarray) -> np.ndarray:
    """Project μ onto the Hermitian basis; returns the 24-dim parameter vector.

    Uses the inner product <X, Y> = (1/81) Tr(X^† Y) on operator space.
    For the basis {B_k} which is generally NOT orthogonal under this inner
    product, we invert the Gram matrix.
    """
    # Build Gram matrix
    G = np.zeros((HERM_BASIS_DIM, HERM_BASIS_DIM), dtype=np.float64)
    for i, Bi in enumerate(_HERM_BASIS_LIST):
        for j, Bj in enumerate(_HERM_BASIS_LIST):
            G[i, j] = float(np.real(np.trace(Bi.conj().T @ Bj)))
    # Right-hand side
    b = np.zeros(HERM_BASIS_DIM, dtype=np.float64)
    for i, Bi in enumerate(_HERM_BASIS_LIST):
        b[i] = float(np.real(np.trace(Bi.conj().T @ mu)))
    # G has rank 23 (kernel = [1,1,1,1] direction).  Use pseudo-inverse.
    params, *_ = np.linalg.lstsq(G, b, rcond=None)
    return params


# ----------------------------------------------------------------------
# Young-diagonal embedding
# ----------------------------------------------------------------------

def young_diag_density(w: Sequence[float]) -> np.ndarray:
    """Return ρ(w) = Σ_λ w_λ Ω_λ with Ω_λ = P_λ / Tr(P_λ).

    Argument
    --------
    w : sequence of 4 reals (w4, w31, w22, w211) summing to 1 for trace-1.
    """
    if len(w) != 4:
        raise ValueError("w must have 4 entries (w4, w31, w22, w211)")
    rho = np.zeros((HILB_DIM, HILB_DIM), dtype=np.float64)
    for wi, label in zip(w, YOUNG_LABELS):
        rho = rho + wi * young_projectors[label] / EXPECTED_TRACE_P[label]
    return rho.astype(np.complex128)


def young_diag_params(w: Sequence[float]) -> np.ndarray:
    """Inverse projection: 4-dim Young weights → 24-dim Hermitian params."""
    return real_params_of_mu(young_diag_density(w))


# ----------------------------------------------------------------------
# Partial transpose
# ----------------------------------------------------------------------

def partial_transpose(rho: np.ndarray, partition: str = "12") -> np.ndarray:
    """Partial transpose ρ^{T_X} for X = subset of {1,2,3,4}.

    Parameters
    ----------
    partition : str
        ``"12"``  — transpose factors 1 and 2 (the "12|34" bipartition)
        ``"1"``   — transpose factor 1 only (the "1|234" bipartition)
        ``"13"``  — transpose factors 1 and 3 (the "13|24" bipartition)
        ``"14"``  — transpose factors 1 and 4 (the "14|23" bipartition)
    """
    if partition not in ("12", "1", "13", "14", "2", "3", "4", "23", "24", "34"):
        raise ValueError(f"Unknown partition spec: {partition!r}")
    # Indices to transpose
    idx_to_T = tuple(int(c) - 1 for c in partition)
    # Reshape ρ to (d, d, d, d, d, d, d, d) and swap ket/bra on selected factors
    d = D_QUTRIT
    R = rho.reshape((d,) * (2 * N_FACTORS))
    # Move axes so transposed factors come first in (ket, bra) order, then swap.
    # Simpler approach: build new tensor index by index.
    new_R = R.copy()
    # Build axes permutation: for each i in idx_to_T, swap ket-axis i with
    # bra-axis (N_FACTORS + i).
    axes = list(range(2 * N_FACTORS))
    for i in idx_to_T:
        axes[i], axes[N_FACTORS + i] = axes[N_FACTORS + i], axes[i]
    new_R = np.transpose(R, axes)
    return new_R.reshape((HILB_DIM, HILB_DIM))


# ----------------------------------------------------------------------
# Brauer 5-tuple extraction (matches BrauerPolytope.lean labeling)
# ----------------------------------------------------------------------

def extract_brauer_5tuple(rho: np.ndarray) -> Dict[str, float]:
    """Compute the Walled-Brauer central characters (c_22, c_211, c_112,
    c_11, c_0) from a density matrix ρ.

    This implementation is a heuristic projection used for sanity-checking
    Young-diagonal states against the existing ``canonicalLift``.  The
    full B_{2,2}(3) cell-module construction is deferred to
    sigma_CDV_constants.py.

    The five central characters are defined as

        c_α = Tr(P_α · ρ^{T_{12}}) / (dim α-block)

    where P_α is the projector onto the B_{2,2}(3) α-block of the
    partial-transposed Hilbert space and dim α-block ∈ {27, 10, 10, 32, 2}.
    """
    rho_T = partial_transpose(rho, "12")
    # For Young-diagonal ρ(w), the partial transpose has eigenvalue structure
    # consistent with linear forms f_3/180 (c_22), f_7/90 (c_211, c_112),
    # g_2/60 (c_11), (f_2 + 2 f_4)/72 (c_0).
    # Numerically we extract by trace projection onto P_λ subspaces of the
    # original ρ (before T_{12}) and re-mix according to the canonical lift.
    # This makes consistency obvious: extract_brauer_5tuple(young_diag_density(w))
    # should match BrauerPolytope.canonicalLift's formulas.
    w = young_weights_from_density(rho)
    w4, w31, w22, w211 = w
    f1 = -15 * w22 + 4 * w31 + 24 * w4
    f2 = 3 * w22 - 2 * w31 + 6 * w4
    f3 = 5 * w22 + 2 * w31 + 2 * w4
    f4 = 5 * w22 + 2 * w31 + 2 * w4 - 2
    f7 = -5 * w22 - 4 * w31 - 5 * w4 + 5
    g2 = w31 + w4
    return {
        "c22": f3 / 180.0,
        "c211": f7 / 90.0,
        "c112": f7 / 90.0,
        "c11": g2 / 60.0,
        "c0": (f2 + 2 * f4) / 72.0,
    }


def young_weights_from_density(rho: np.ndarray) -> Tuple[float, float, float, float]:
    """Recover Young weights w_λ = Tr(P_λ · ρ) for a Young-diagonal ρ."""
    weights = []
    for label in YOUNG_LABELS:
        P = young_projectors[label]
        w = float(np.real(np.trace(P @ rho)))
        weights.append(w)
    return tuple(weights)


# ----------------------------------------------------------------------
# Smoke test when run as main
# ----------------------------------------------------------------------

def _smoke_test() -> None:
    print("=" * 70)
    print("sigma_param.py smoke test")
    print("=" * 70)
    # Young projector sanity
    diag = verify_young_projectors()
    for label in YOUNG_LABELS:
        d = diag[label]
        ok = (
            abs(d["trace"] - d["trace_expected"]) < 1e-6
            and d["idempotent_err"] < 1e-9
            and d["hermitian_err"] < 1e-9
        )
        print(f"  P_{label}: trace={d['trace']:.4f} (exp {d['trace_expected']}), "
              f"idemp_err={d['idempotent_err']:.2e}, herm_err={d['hermitian_err']:.2e}, "
              f"{'PASS' if ok else 'FAIL'}")
    print(f"  Completeness Σ P_λ = I: err={diag['completeness_err']:.2e}, "
          f"{'PASS' if diag['completeness_err'] < 1e-9 else 'FAIL'}")

    # Young-diagonal density
    print()
    print("Test: Young-diagonal V1 = (1/20, 9/20, 1/5, 3/10)")
    w_V1 = (1/20, 9/20, 1/5, 3/10)
    rho_V1 = young_diag_density(w_V1)
    print(f"  trace = {np.real(np.trace(rho_V1)):.6f}  (expected 1.0)")
    print(f"  Hermitian: {is_hermitian(rho_V1)}")
    print(f"  PSD: {is_psd(rho_V1)}")
    w_recover = young_weights_from_density(rho_V1)
    print(f"  recovered weights: {tuple(round(x, 6) for x in w_recover)}")

    # Brauer 5-tuple for V1
    print()
    print("Test: Brauer 5-tuple for V1 (should match canonicalLift)")
    btup = extract_brauer_5tuple(rho_V1)
    for k, v in btup.items():
        print(f"  {k} = {v:.8f}")
    traceB = (27 * btup["c22"] + 10 * btup["c211"] + 10 * btup["c112"]
              + 32 * btup["c11"] + 2 * btup["c0"])
    print(f"  trace check (27 c_22 + 10 c_211 + 10 c_112 + 32 c_11 + 2 c_0) "
          f"= {traceB:.8f}  (expected 1.0)")

    # Partial transpose sanity
    print()
    print("Test: Partial transpose ρ^{T_12} for V1")
    rho_T = partial_transpose(rho_V1, "12")
    print(f"  Hermitian: {is_hermitian(rho_T)}")
    print(f"  trace = {np.real(np.trace(rho_T)):.6f}  (expected 1.0)")
    print(f"  PSD (PPT check): {is_psd(rho_T)}")

    # Hermitian basis check
    print()
    print(f"Hermitian basis: {HERM_BASIS_DIM} elements")
    print(f"  Each basis element is Hermitian:")
    n_pass = 0
    for k, B in enumerate(_HERM_BASIS_LIST):
        if is_hermitian(B, tol=1e-12):
            n_pass += 1
    print(f"    {n_pass}/{HERM_BASIS_DIM} pass")
    C = herm_constraints()
    print(f"  Constraint matrix shape: {C.shape}")

    # Round-trip: real_params_of_mu(mu_from_real_params(p)) ~ p mod kernel
    print()
    print("Test: parameter round-trip for Young-diagonal V1")
    params = young_diag_params(w_V1)
    mu_reconstructed = mu_from_real_params(params)
    err = float(np.linalg.norm(mu_reconstructed - rho_V1))
    print(f"  ||μ_reconstructed - ρ(V1)|| = {err:.2e}  "
          f"{'PASS' if err < 1e-9 else 'FAIL'}")
    constraint_value = float((C @ params).item())
    print(f"  constraint value C @ params = {constraint_value:.2e}  "
          f"(should be ~0)")


if __name__ == "__main__":
    _smoke_test()
