"""Linear witness fitting utilities."""
from __future__ import annotations

import math
from typing import Dict, Iterable, List, Sequence

try:  # Optional for environments without compiled dependencies.
    import numpy as np  # type: ignore
except Exception:  # pragma: no cover - dependency optional at runtime
    np = None

try:
    from scipy.optimize import minimize  # type: ignore
except Exception:  # pragma: no cover - dependency optional at runtime
    minimize = None

from young_simplex.youngsym.dataset import Sample


def _vectorize(sample: Sample, feature_names: Sequence[str]):
    values = [float(sample.features[name]) for name in feature_names]
    values.append(1.0)
    if np is not None:
        return np.asarray(values, dtype=float)
    return values


def _dot(lhs, rhs) -> float:
    if np is not None:
        return float(np.dot(lhs, rhs))
    return float(sum(a * b for a, b in zip(lhs, rhs)))


def _percentile(values: List[float], percentile: float) -> float:
    if not values:
        return 0.0
    data = sorted(values)
    if np is not None:
        return float(np.percentile(data, percentile))
    k = (len(data) - 1) * percentile / 100.0
    lower = math.floor(k)
    upper = math.ceil(k)
    if lower == upper:
        return float(data[int(k)])
    return float(data[lower] * (upper - k) + data[upper] * (k - lower))


def _mean_std(values: List[float]) -> tuple[float, float]:
    if not values:
        return 0.0, 0.0
    mean = sum(values) / len(values)
    variance = sum((v - mean) ** 2 for v in values) / len(values)
    return mean, math.sqrt(variance)


def _scipy_optimize(
    pos_matrix,
    neg_matrix,
    pos_means,
    weight_bound: float,
    l2_reg: float,
    margin: float,
    objective: str,
):
    if minimize is None or np is None:
        return None

    pos_matrix = np.stack(pos_matrix)
    neg_matrix = np.stack(neg_matrix)
    pos_means = [(weight, np.asarray(mean, dtype=float)) for weight, mean in pos_means]

    def objective(weights: np.ndarray) -> float:
        weighted_margins = [float(w * (mean @ weights)) for w, mean in pos_means]
        if objective == "maxmin":
            margin_loss = -min(weighted_margins)
        else:
            margin_loss = -sum(weighted_margins)
        if l2_reg:
            margin_loss += 0.5 * float(l2_reg) * float(weights @ weights)
        return margin_loss

    def jac(weights: np.ndarray) -> np.ndarray:
        weighted_margins = [float(w * (mean @ weights)) for w, mean in pos_means]
        if objective == "maxmin":
            min_idx = min(range(len(pos_means)), key=lambda i: weighted_margins[i])
            grad = -pos_means[min_idx][0] * pos_means[min_idx][1]
        else:
            grad = -sum(weight * mean for weight, mean in pos_means)
        if l2_reg:
            grad = grad + float(l2_reg) * weights
        return grad

    constraints = []
    for vec in neg_matrix:
        constraints.append({"type": "ineq", "fun": lambda w, v=vec: -float(v @ w) - float(margin)})
    for vec in pos_matrix:
        constraints.append({"type": "ineq", "fun": lambda w, v=vec: float(v @ w)})

    eps = 1e-9
    dim = len(pos_means[0][1])
    inner = max(weight_bound - eps, 0.0)
    bounds = [(-inner, inner)] * dim

    result = minimize(
        objective,
        x0=np.zeros_like(pos_means[0][1]),
        method="SLSQP",
        jac=jac,
        bounds=bounds,
        constraints=constraints,
        options={"maxiter": 1000, "ftol": 1e-9},
    )

    # TODO: remove debug logging once behaviour is verified
    print(
        "debug: using_scipy",
        True,
        "np",
        np is not None,
        "minimize",
        minimize is not None,
    )

    print(
        "debug:maxabs",
        float(np.max(np.abs(result.x))),
        "weight_bound",
        weight_bound,
    )

    if result.success:
        return result.x
    return None


def _fallback_optimize(
    pos_matrix: List[List[float]],
    neg_matrix: List[List[float]],
    pos_means: List[tuple],
    weight_bound: float,
    l2_reg: float,
    margin: float,
    objective: str,
    max_iter: int = 2000,
    lr: float = 0.05,
    penalty: float = 5.0,
):
    dim = len(pos_matrix[0])
    weights = [0.0 for _ in range(dim)]
    bound_limit = max(weight_bound - 1e-9, 0.0)

    def _clip(value: float) -> float:
        if bound_limit == 0:
            return 0.0
        return max(-bound_limit, min(bound_limit, value))

    for _ in range(max_iter):
        if objective == "maxmin":
            margins = [weight * _dot(weights, mean) for weight, mean, _ in pos_means]
            min_idx = min(range(len(pos_means)), key=lambda i: margins[i])
            grad = [-pos_means[min_idx][0] * m for m in pos_means[min_idx][1]]
        else:
            grad = [0.0 for _ in range(dim)]
            for weight, mean, _label in pos_means:
                for i, value in enumerate(mean):
                    grad[i] -= weight * value
        if l2_reg:
            grad = [g + l2_reg * w for g, w in zip(grad, weights)]

        for vec in neg_matrix:
            score = _dot(weights, vec)
            if score > -margin:
                factor = 2.0 * penalty * (score + margin)
                for i, value in enumerate(vec):
                    grad[i] += factor * value

        for vec in pos_matrix:
            score = _dot(weights, vec)
            if score < 0:
                factor = -2.0 * penalty * score
                for i, value in enumerate(vec):
                    grad[i] += factor * value

        max_update = 0.0
        for i in range(dim):
            delta = lr * grad[i]
            weights[i] -= delta
            weights[i] = _clip(weights[i])
            max_update = max(max_update, abs(delta))

        for vec in neg_matrix:
            score = _dot(weights, vec)
            if score > -margin:
                norm_sq = sum(v * v for v in vec) or 1.0
                correction = (score + margin + 1e-6) / norm_sq
                for i, value in enumerate(vec):
                    weights[i] -= correction * value
                    weights[i] = _clip(weights[i])

        for vec in pos_matrix:
            score = _dot(weights, vec)
            if score < 0:
                norm_sq = sum(v * v for v in vec) or 1.0
                correction = (score - 1e-6) / norm_sq
                for i, value in enumerate(vec):
                    weights[i] -= correction * value
                    weights[i] = _clip(weights[i])

        if max_update < 1e-6:
            break

    for vec in neg_matrix:
        score = _dot(weights, vec)
        if score > 0:
            norm_sq = sum(v * v for v in vec) or 1.0
            correction = (score + 1e-6) / norm_sq
            for i, value in enumerate(vec):
                weights[i] -= correction * value
                weights[i] = _clip(weights[i])

    for vec in pos_matrix:
        score = _dot(weights, vec)
        if score < 0:
            norm_sq = sum(v * v for v in vec) or 1.0
            correction = (score - 1e-6) / norm_sq
            for i, value in enumerate(vec):
                weights[i] -= correction * value
                weights[i] = _clip(weights[i])

    max_neg = max(_dot(weights, vec) for vec in neg_matrix)
    min_pos = min(_dot(weights, vec) for vec in pos_matrix)
    upper = -margin - max_neg - 1e-6
    lower = -min_pos + 1e-6
    if upper < lower:
        delta = upper
    else:
        delta = upper
    weights[-1] = _clip(weights[-1] + delta)

    return weights


def train_linear_witness(
    samples: Sequence[Sample],
    feature_names: Sequence[str],
    positive_labels: Sequence[str] = ("ghz", "w", "antisymmetric"),
    negative_labels: Sequence[str] = ("biseparable", "separable"),
    weight_bound: float = 10.0,
    l2_reg: float = 0.05,
    margin: float = 1e-3,
    class_weights: Dict[str, float] | None = None,
    objective: str = "weighted",
) -> object:
    """Train a linear witness W(x)=w·x with constraints on negatives.

    The optimisation maximises the mean margin on the positive classes while
    keeping all specified negative classes non-positive. A bias term is appended
    automatically so callers should omit it from ``feature_names``.
    """

    positive = [s for s in samples if s.label in positive_labels]
    negative = [s for s in samples if s.label in negative_labels]

    if not positive:
        raise ValueError("No positive-labelled samples provided")
    if not negative:
        raise ValueError("No negative-labelled samples provided")

    pos_matrix = [_vectorize(s, feature_names) for s in positive]
    neg_matrix = [_vectorize(s, feature_names) for s in negative]

    grouped: Dict[str, List[List[float]]] = {lbl: [] for lbl in positive_labels}
    for sample, vec in zip(positive, pos_matrix):
        grouped[sample.label].append(vec)

    weight_lookup = class_weights or {}
    pos_means = []
    for label, vectors in grouped.items():
        if not vectors:
            continue
        mean_vec = [sum(values) / len(vectors) for values in zip(*vectors)]
        pos_means.append((weight_lookup.get(label, 1.0), mean_vec, label))

    scipy_solution = _scipy_optimize(
        pos_matrix,
        neg_matrix,
        [(weight, mean) for weight, mean, _ in pos_means],
        weight_bound,
        l2_reg,
        margin,
        objective,
    )
    if scipy_solution is not None:
        return scipy_solution

    weights = _fallback_optimize(
        pos_matrix,
        neg_matrix,
        pos_means,
        weight_bound,
        l2_reg,
        margin,
        objective,
    )
    if np is not None:
        return np.asarray(weights, dtype=float)
    return weights


def evaluate_witness(
    samples: Iterable[Sample],
    weights,
    feature_names: Sequence[str],
    threshold: float = 0.0,
    negative_labels: Sequence[str] = ("separable", "biseparable"),
) -> Dict[str, object]:
    totals: Dict[str, int] = {}
    detections: Dict[str, int] = {}
    fpr: Dict[str, float] = {lbl: 0.0 for lbl in negative_labels}
    scores: Dict[str, list] = {lbl: [] for lbl in negative_labels}

    for sample in samples:
        totals[sample.label] = totals.get(sample.label, 0) + 1
        score = _dot(weights, _vectorize(sample, feature_names))
        detected = score > threshold
        if sample.label in scores:
            scores[sample.label].append(score)
        if detected:
            detections[sample.label] = detections.get(sample.label, 0) + 1
            if sample.label in negative_labels:
                fpr[sample.label] += 1

    tpr_by_label = {}
    for label, total in totals.items():
        if label in negative_labels:
            continue
        tpr_by_label[label] = detections.get(label, 0) / total if total else 0.0

    margin_summary: Dict[str, Dict[str, float]] = {}
    worst_margin = float("-inf")
    for label in list(fpr):
        total = totals.get(label, 0)
        fpr[label] = fpr[label] / total if total else 0.0
        label_scores = scores.get(label, [])
        if label_scores:
            margin_summary[label] = {
                "max_score": max(label_scores),
                "q95_score": _percentile(label_scores, 95),
            }
            worst_margin = max(worst_margin, margin_summary[label]["max_score"])

    if worst_margin == float("-inf"):
        worst_margin = 0.0

    return {
        "weights": weights,
        "tpr_by_label": tpr_by_label,
        "fpr": fpr,
        "totals": totals,
        "detections": detections,
        "margin_summary": margin_summary,
        "worst_margin": worst_margin,
    }


def evaluate_witness_across_seeds(
    sample_splits: Sequence[Iterable[Sample]],
    weights,
    feature_names: Sequence[str],
    threshold: float = 0.0,
    negative_labels: Sequence[str] = ("separable", "biseparable"),
) -> Dict[str, object]:
    per_seed = [
        evaluate_witness(split, weights, feature_names, threshold, negative_labels)
        for split in sample_splits
    ]

    labels = set()
    for result in per_seed:
        labels.update(result["tpr_by_label"].keys())
        labels.update(result["fpr"].keys())

    tpr_stats: Dict[str, tuple[float, float]] = {}
    fpr_stats: Dict[str, tuple[float, float]] = {}
    for label in labels:
        tpr_values = [r["tpr_by_label"].get(label, 0.0) for r in per_seed]
        fpr_values = [r["fpr"].get(label, 0.0) for r in per_seed]
        tpr_stats[label] = _mean_std(tpr_values)
        fpr_stats[label] = _mean_std(fpr_values)

    worst_margin = max((r["worst_margin"] for r in per_seed), default=0.0)

    return {
        "by_seed": per_seed,
        "tpr_mean": {k: v[0] for k, v in tpr_stats.items()},
        "tpr_std": {k: v[1] for k, v in tpr_stats.items()},
        "fpr_mean": {k: v[0] for k, v in fpr_stats.items()},
        "fpr_std": {k: v[1] for k, v in fpr_stats.items()},
        "worst_margin": worst_margin,
    }


def train_dual_witnesses(
    samples: Sequence[Sample],
    mix_features: Sequence[str],
    asym_features: Sequence[str],
    negative_labels: Sequence[str] = ("biseparable", "separable"),
    margin: float = 1e-3,
    class_weights: Dict[str, float] | None = None,
    objective: str = "weighted",
    weight_bound: float = 10.0,
    l2_reg: float = 0.05,
):
    mix_weights = train_linear_witness(
        samples,
        mix_features,
        positive_labels=("ghz", "w"),
        negative_labels=negative_labels,
        weight_bound=weight_bound,
        l2_reg=l2_reg,
        margin=margin,
        class_weights=class_weights,
        objective=objective,
    )

    asym_weights = train_linear_witness(
        samples,
        asym_features,
        positive_labels=("antisymmetric",),
        negative_labels=negative_labels,
        weight_bound=weight_bound,
        l2_reg=l2_reg,
        margin=margin,
        class_weights=class_weights,
        objective=objective,
    )

    return mix_weights, asym_weights


def evaluate_combined_witness(
    samples: Iterable[Sample],
    mix_weights,
    asym_weights,
    mix_features: Sequence[str],
    asym_features: Sequence[str],
    threshold: float = 0.0,
    negative_labels: Sequence[str] = ("separable", "biseparable"),
) -> Dict[str, object]:
    totals: Dict[str, int] = {}
    detections: Dict[str, int] = {}
    fpr: Dict[str, float] = {lbl: 0.0 for lbl in negative_labels}
    scores: Dict[str, list] = {lbl: [] for lbl in negative_labels}
    component_scores: Dict[str, Dict[str, List[float]]] = {}

    for sample in samples:
        totals[sample.label] = totals.get(sample.label, 0) + 1
        mix_score = _dot(mix_weights, _vectorize(sample, mix_features))
        asym_score = _dot(asym_weights, _vectorize(sample, asym_features))
        combined_score = max(mix_score, asym_score)

        label_components = component_scores.setdefault(sample.label, {"mix": [], "asym": []})
        label_components["mix"].append(mix_score)
        label_components["asym"].append(asym_score)

        detected = combined_score > threshold
        if sample.label in scores:
            scores[sample.label].append(combined_score)
        if detected:
            detections[sample.label] = detections.get(sample.label, 0) + 1
            if sample.label in negative_labels:
                fpr[sample.label] += 1

    tpr_by_label = {}
    for label, total in totals.items():
        if label in negative_labels:
            continue
        tpr_by_label[label] = detections.get(label, 0) / total if total else 0.0

    margin_summary: Dict[str, Dict[str, float]] = {}
    worst_margin = float("-inf")
    for label in list(fpr):
        total = totals.get(label, 0)
        fpr[label] = fpr[label] / total if total else 0.0
        label_scores = scores.get(label, [])
        if label_scores:
            margin_summary[label] = {
                "max_score": max(label_scores),
                "q95_score": _percentile(label_scores, 95),
            }
            worst_margin = max(worst_margin, margin_summary[label]["max_score"])

    if worst_margin == float("-inf"):
        worst_margin = 0.0

    return {
        "tpr_by_label": tpr_by_label,
        "fpr": fpr,
        "totals": totals,
        "detections": detections,
        "margin_summary": margin_summary,
        "worst_margin": worst_margin,
        "component_scores": component_scores,
    }
