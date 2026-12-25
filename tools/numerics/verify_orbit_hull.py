#!/usr/bin/env python3
r"""
verify_orbit_hull.py — ユニタリ軌道凸包 (subsec:orbit-bisep) の数値検証.

検証対象:

* lem:orbit-reduce（軌道の簡約）
    - $U(\pi)\,u\,U(\pi)^\dagger = \bigotimes_k u_{\pi^{-1}(k)}$
      （積ユニタリの置換共役）
    - $\mathrm{Ad}_{U(\pi)u}(\rho(w)) = \mathrm{Ad}_{u^\pi}(\rho(w))$
    - 固定性 $\mathrm{Ad}_{U^{\otimes 4}}\rho(w)=\rho(w)$,
      $\mathrm{Ad}_{U(\pi)}\rho(w)=\rho(w)$

* prop:orbit-strict（真の拡張の証人 $X=\mathrm{Ad}_g(\Omega_{[4]})$,
  $g=u\otimes I^{\otimes 3}$, $u=\ket{0}\bra{1}+\ket{1}\bra{0}+\ket{2}\bra{2}$）
    - $\mathrm{Spec}\,X = \{1/15\ (\times 15),\ 0\ (\times 66)\}$
    - $\{15,45,12,9\}$ の部分和で 15 になるのは $\{15\}$ のみ（rank 論法）
    - $X\ket{1000} = \tfrac{1}{15}\ket{1000}$,
      $\Omega_{[4]}\ket{1000}$ の $\ket{0100}$ 成分 $= 1/60$
    - $X\ket{0100} = \tfrac{1}{90}(\ket{0100}+\ket{0010}+\ket{0001}
      +\ket{1110}+\ket{1101}+\ket{1011})$
    - $\max_\pi \|U(\pi)XU(\pi)^\dagger - X\| > 0$（$S_4$-不変でない）

* prop:orbit-fixed-point（不動点）
    - $\rho(w_*) = I/81$, $w_* = (15,45,12,9)/81$
    - $\mathrm{Ad}_u(I/81) = I/81$
    - $\mathrm{Ad}_u(\rho(w))$ の Young 重みは非負・和 1
      （$\mathcal Y$-像が $\rho(\Delta)$ に入る前提）

使い方::

    python3 -m tools.numerics.verify_orbit_hull
"""
from __future__ import annotations

import sys
from itertools import combinations
from typing import Dict, List, Sequence, Tuple

import numpy as np

from tools.sigma_extension.sigma_param import (
    EXPECTED_TRACE_P,
    S4,
    U_sigma_dict,
    YOUNG_LABELS,
    inverse_perm,
    young_diag_density,
    young_projectors,
)

HILB_DIM = 81
TOL = 1e-10


# ----------------------------------------------------------------------
# 基本ヘルパー
# ----------------------------------------------------------------------


def flat_index(t: Sequence[int]) -> int:
    """テンソル添字 (a,b,c,d) の平坦化（基数 3）."""
    a, b, c, d = t
    return 27 * a + 9 * b + 3 * c + d


def basis_vec(t: Sequence[int]) -> np.ndarray:
    v = np.zeros(HILB_DIM, dtype=np.complex128)
    v[flat_index(t)] = 1.0
    return v


def haar_u3(rng: np.random.Generator) -> np.ndarray:
    """Haar 測度に従う U(3) 乱数（QR + 位相規格化）."""
    z = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
    q, r = np.linalg.qr(z)
    ph = np.diag(r).copy()
    ph /= np.abs(ph)
    return q * ph


def kron4(us: Sequence[np.ndarray]) -> np.ndarray:
    out = us[0]
    for m in us[1:]:
        out = np.kron(out, m)
    return out


def random_weight(rng: np.random.Generator) -> Tuple[float, float, float, float]:
    w = rng.dirichlet(np.ones(4))
    return tuple(float(x) for x in w)


def adj(g: np.ndarray, rho: np.ndarray) -> np.ndarray:
    return g @ rho @ g.conj().T


# ----------------------------------------------------------------------
# lem:orbit-reduce
# ----------------------------------------------------------------------


def verify_orbit_reduce(rng: np.random.Generator) -> Tuple[bool, float]:
    """U(π)u U(π)† = ⊗_k u_{π^{-1}(k)} と Ad の一致, ρ(w) の固定性."""
    max_err = 0.0
    for _ in range(8):
        pi = S4[rng.integers(len(S4))]
        inv = inverse_perm(pi)
        us = [haar_u3(rng) for _ in range(4)]
        w = random_weight(rng)
        rho = young_diag_density(w)

        U_pi = U_sigma_dict[pi]
        u = kron4(us)
        u_pi_conj = U_pi @ u @ U_pi.conj().T
        u_pi_pred = kron4([us[inv[k]] for k in range(4)])
        max_err = max(max_err, float(np.abs(u_pi_conj - u_pi_pred).max()))

        lhs = adj(U_pi @ u, rho)
        rhs = adj(u_pi_pred, rho)
        max_err = max(max_err, float(np.abs(lhs - rhs).max()))

        # 固定性
        U = haar_u3(rng)
        diag = kron4([U, U, U, U])
        max_err = max(max_err, float(np.abs(adj(diag, rho) - rho).max()))
        max_err = max(max_err, float(np.abs(adj(U_pi, rho) - rho).max()))
    return max_err < 1e-9, max_err


# ----------------------------------------------------------------------
# prop:orbit-strict
# ----------------------------------------------------------------------


def witness_X() -> Tuple[np.ndarray, np.ndarray]:
    """X = Ad_{u⊗I⊗I⊗I}(Ω_[4]) と Ω_[4] を返す."""
    omega4 = young_projectors["y4"].astype(np.complex128) / EXPECTED_TRACE_P["y4"]
    u3 = np.array([[0, 1, 0], [1, 0, 0], [0, 0, 1]], dtype=np.complex128)
    g = kron4([u3, np.eye(3), np.eye(3), np.eye(3)])
    return adj(g, omega4), omega4


def verify_strict_spectrum() -> Tuple[bool, str]:
    X, _ = witness_X()
    eigs = np.linalg.eigvalsh(X)
    n_zero = int(np.sum(np.abs(eigs) < 1e-9))
    n_15 = int(np.sum(np.abs(eigs - 1.0 / 15.0) < 1e-9))
    ok = (n_zero == 66) and (n_15 == 15)
    return ok, f"eig 1/15 ×{n_15}, 0 ×{n_zero}"


def verify_strict_subset_sum() -> Tuple[bool, str]:
    ranks = (15, 45, 12, 9)
    hits = [
        s
        for r in range(1, 5)
        for s in combinations(ranks, r)
        if sum(s) == 15
    ]
    return hits == [(15,)], f"subset sums to 15: {hits}"


def verify_strict_test_vectors() -> Tuple[bool, float]:
    X, omega4 = witness_X()
    max_err = 0.0

    e1000 = basis_vec((1, 0, 0, 0))
    lhs = X @ e1000
    max_err = max(max_err, float(np.abs(lhs - e1000 / 15.0).max()))

    # Ω_[4]|1000⟩ の |0100⟩ 成分 = 1/60
    comp = (omega4 @ e1000)[flat_index((0, 1, 0, 0))]
    max_err = max(max_err, float(abs(comp - 1.0 / 60.0)))

    # X ≠ Ω_[4]
    dist = float(np.linalg.norm(X - omega4))
    ok_dist = dist > 1e-2

    # X|0100⟩ = (1/90)(|0100⟩+|0010⟩+|0001⟩+|1110⟩+|1101⟩+|1011⟩)
    e0100 = basis_vec((0, 1, 0, 0))
    pred = sum(
        basis_vec(t)
        for t in [
            (0, 1, 0, 0),
            (0, 0, 1, 0),
            (0, 0, 0, 1),
            (1, 1, 1, 0),
            (1, 1, 0, 1),
            (1, 0, 1, 1),
        ]
    ) / 90.0
    max_err = max(max_err, float(np.abs(X @ e0100 - pred).max()))

    return ok_dist and max_err < 1e-9, max_err


def verify_strict_not_s4_invariant() -> Tuple[bool, str]:
    X, _ = witness_X()
    dev = max(
        float(np.linalg.norm(adj(U_sigma_dict[pi], X) - X)) for pi in S4
    )
    return dev > 1e-2, f"max_pi ||Ad_pi X - X|| = {dev:.3f}"


# ----------------------------------------------------------------------
# prop:orbit-fixed-point
# ----------------------------------------------------------------------


def verify_fixed_point(rng: np.random.Generator) -> Tuple[bool, float]:
    w_star = (15.0 / 81.0, 45.0 / 81.0, 12.0 / 81.0, 9.0 / 81.0)
    rho_star = young_diag_density(w_star)
    max_err = float(np.abs(rho_star - np.eye(HILB_DIM) / 81.0).max())
    for _ in range(4):
        u = kron4([haar_u3(rng) for _ in range(4)])
        max_err = max(
            max_err,
            float(np.abs(adj(u, np.eye(HILB_DIM) / 81.0) - np.eye(HILB_DIM) / 81.0).max()),
        )
    return max_err < 1e-9, max_err


def verify_orbit_weights_in_simplex(rng: np.random.Generator) -> Tuple[bool, str]:
    """Ad_u(ρ(w)) の Young 重み：非負・和 1（Y-像が ρ(Δ) に入る前提）."""
    max_neg = 0.0
    max_sum_dev = 0.0
    example: Dict[str, float] = {}
    for trial in range(8):
        w = random_weight(rng)
        u = kron4([haar_u3(rng) for _ in range(4)])
        tau = adj(u, young_diag_density(w))
        weights = {
            label: float(np.real(np.trace(young_projectors[label] @ tau)))
            for label in YOUNG_LABELS
        }
        s = sum(weights.values())
        max_sum_dev = max(max_sum_dev, abs(s - 1.0))
        max_neg = max(max_neg, max(0.0, -min(weights.values())))
        if trial == 0:
            example = weights
    ok = max_sum_dev < 1e-9 and max_neg < 1e-9
    return ok, (
        f"max |sum-1| = {max_sum_dev:.2e}, max neg = {max_neg:.2e}, "
        f"例 Φ(Ad_u ρ(w)) = ({example['y4']:.3f}, {example['y31']:.3f}, "
        f"{example['y22']:.3f}, {example['y211']:.3f})"
    )


# ----------------------------------------------------------------------
# 実行
# ----------------------------------------------------------------------


def run_all(seed: int = 0) -> int:
    rng = np.random.default_rng(seed)
    results: List[Tuple[str, bool, str]] = []

    ok, err = verify_orbit_reduce(rng)
    results.append((
        "lem:orbit-reduce  U(π)uU(π)† = ⊗u_{π^{-1}(k)}, Ad 一致, ρ(w) 固定性",
        ok,
        f"max err = {err:.2e}",
    ))

    ok, info = verify_strict_spectrum()
    results.append((
        "prop:orbit-strict  Spec X = {1/15 ×15, 0 ×66}",
        ok,
        info,
    ))

    ok, info = verify_strict_subset_sum()
    results.append((
        "prop:orbit-strict  rank 論法（部分和 15 は {15} のみ）",
        ok,
        info,
    ))

    ok, err = verify_strict_test_vectors()
    results.append((
        "prop:orbit-strict  X|1000⟩, Ω_[4]|1000⟩, X|0100⟩ の閉形式",
        ok,
        f"max err = {err:.2e}",
    ))

    ok, info = verify_strict_not_s4_invariant()
    results.append((
        "prop:orbit-strict  X は S_4-不変でない",
        ok,
        info,
    ))

    ok, err = verify_fixed_point(rng)
    results.append((
        "prop:orbit-fixed-point  ρ(w_*) = I/81, Ad_u(I/81) = I/81",
        ok,
        f"max err = {err:.2e}",
    ))

    ok, info = verify_orbit_weights_in_simplex(rng)
    results.append((
        "prop:orbit-fixed-point(iii)  Φ(Ad_u ρ(w)) ∈ Δ",
        ok,
        info,
    ))

    print("=" * 78)
    print("ユニタリ軌道凸包 (subsec:orbit-bisep) の数値検証")
    print("=" * 78)
    n_pass = 0
    for name, ok, info in results:
        tag = "PASS" if ok else "FAIL"
        print(f"  [{tag}] {name}")
        print(f"         {info}")
        if ok:
            n_pass += 1
    print("-" * 78)
    print(f"合計: {n_pass} / {len(results)} 通過")
    return 0 if n_pass == len(results) else 1


if __name__ == "__main__":
    sys.exit(run_all())
