"""Witness cover construction and greedy selection."""
from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, Iterable, List, Sequence, Tuple

try:  # Optional dependency
    import numpy as np  # type: ignore
except Exception:  # pragma: no cover - numpy may be unavailable
    np = None

from young_simplex.youngsym.witness_pool import WitnessCandidate, detect, score_witness


@dataclass
class CoverResult:
    selected: List[WitnessCandidate]
    uncovered_indices: List[int]
    cover_matrix: np.ndarray
    scores: List[dict]


def build_cover_matrix(
    candidates: Sequence[WitnessCandidate],
    targets: Sequence[object],
    tol: float = 1e-9,
):
    """Return binary cover matrix of shape (witnesses, targets)."""

    if np is not None:
        matrix = np.zeros((len(candidates), len(targets)), dtype=int)
        for i, candidate in enumerate(candidates):
            for j, rho in enumerate(targets):
                if detect(candidate.W, rho, tol=tol):
                    matrix[i, j] = 1
        return matrix

    matrix = [[0 for _ in targets] for _ in candidates]
    for i, candidate in enumerate(candidates):
        for j, rho in enumerate(targets):
            if detect(candidate.W, rho, tol=tol):
                matrix[i][j] = 1
    return matrix


def greedy_set_cover(
    cover_sets: List[set],
    costs: List[float] | None = None,
    universe: set | None = None,
    max_sets: int | None = None,
) -> List[int]:
    """Greedy set cover returning selected indices."""

    remaining = set(universe) if universe is not None else set().union(*cover_sets)
    selected: List[int] = []
    costs = costs or [1.0 for _ in cover_sets]

    while remaining:
        best_idx = None
        best_gain = -1.0
        for idx, cover in enumerate(cover_sets):
            if idx in selected:
                continue
            gain = len(remaining.intersection(cover)) / float(costs[idx])
            if gain > best_gain + 1e-12:
                best_idx = idx
                best_gain = gain
        if best_idx is None or best_gain <= 0:
            break
        selected.append(best_idx)
        remaining -= cover_sets[best_idx]
        if max_sets is not None and len(selected) >= max_sets:
            break
    return selected


def select_witnesses_greedy(
    candidates: Sequence[WitnessCandidate],
    targets: Sequence[np.ndarray],
    guards: Sequence[np.ndarray],
    tol: float = 1e-9,
    fp_budget: float = 0.0,
    max_witnesses: int | None = None,
) -> CoverResult:
    """Evaluate candidates and return greedy cover selection."""

    scores: List[dict] = []
    admissible_candidates: List[WitnessCandidate] = []
    cover_sets: List[set] = []
    costs: List[float] = []

    for candidate in candidates:
        stats = score_witness(candidate.W, targets=targets, guards=guards, tol=tol)
        scores.append({"candidate": candidate, **stats})
        if stats["fpr"] <= fp_budget:
            admissible_candidates.append(candidate)
            cover_sets.append(set(stats["detected_target_indices"]))
            costs.append(1.0 + stats["fpr"])

    universe = set(range(len(targets)))
    selected_indices = greedy_set_cover(
        cover_sets, costs=costs, universe=universe, max_sets=max_witnesses
    )

    selected_candidates = [admissible_candidates[i] for i in selected_indices]
    selected_covers = [cover_sets[i] for i in selected_indices]
    covered = set().union(*selected_covers) if selected_covers else set()
    uncovered = sorted(universe - covered)

    matrix = build_cover_matrix(admissible_candidates, targets=targets, tol=tol)

    return CoverResult(
        selected=selected_candidates,
        uncovered_indices=uncovered,
        cover_matrix=matrix,
        scores=scores,
    )
