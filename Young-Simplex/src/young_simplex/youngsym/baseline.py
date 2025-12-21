"""Baseline experiment and witness evaluation utilities.

This module exposes a CLI so the experiment can be run with:
    python -m youngsym.baseline --d 3 --n 150 --seed 1234
"""
from __future__ import annotations

import argparse
import math
from collections import Counter, defaultdict
from typing import Dict, Iterable, List

from young_simplex.youngsym.dataset import Sample, generate_samples


BetaMode = str


def _percentile(values: List[float], percentile: float) -> float:
    if not values:
        return 0.0
    data = sorted(values)
    k = (len(data) - 1) * percentile / 100.0
    lower = math.floor(k)
    upper = math.ceil(k)
    if lower == upper:
        return float(data[int(k)])
    return float(data[lower] * (upper - k) + data[upper] * (k - lower))


def label_p_asym(samples: Iterable[Sample]) -> Dict[str, List[float]]:
    grouped: Dict[str, List[float]] = defaultdict(list)
    for sample in samples:
        grouped[sample.label].append(sample.features["p_asym"])
    return grouped


def summarize_p_asym(grouped: Dict[str, List[float]]) -> Dict[str, Dict[str, float]]:
    summary: Dict[str, Dict[str, float]] = {}
    for label, values in grouped.items():
        summary[label] = {
            "count": len(values),
            "mean": sum(values) / len(values) if values else 0.0,
            "max": max(values) if values else 0.0,
            "q95": _percentile(values, 95.0),
        }
    return summary


def estimate_beta(grouped: Dict[str, List[float]], mode: BetaMode) -> float:
    if mode == "max_sep":
        return float(max(grouped.get("separable", [0.0])))
    if mode == "max_bisep":
        return float(max(grouped.get("biseparable", [0.0])))
    if mode == "q95_sep":
        return float(_percentile(grouped.get("separable", [0.0]), 95))
    if mode == "q95_bisep":
        return float(_percentile(grouped.get("biseparable", [0.0]), 95))
    raise ValueError(f"Unknown beta mode: {mode}")


def evaluate_witness(samples: Iterable[Sample], beta: float, tol: float = 1e-9) -> dict:
    totals = Counter()
    detections = Counter()
    false_positive_sep = 0
    false_positive_bisep = 0

    for sample in samples:
        label = sample.label
        detected = sample.features["p_asym"] > beta + tol
        totals[label] += 1
        if detected:
            detections[label] += 1
            if label == "separable":
                false_positive_sep += 1
            if label == "biseparable":
                false_positive_bisep += 1

    genuine_labels = [lbl for lbl in totals if lbl not in {"separable", "biseparable"}]
    genuine_total = sum(totals[label] for label in genuine_labels)
    genuine_detected = sum(detections[label] for label in genuine_labels)

    tpr_by_label = {
        label: detections[label] / totals[label] if totals[label] else 0.0
        for label in genuine_labels
    }

    return {
        "false_positive_rate_sep": false_positive_sep / totals["separable"] if totals["separable"] else 0.0,
        "false_positive_rate_biseparable": false_positive_bisep / totals["biseparable"]
        if totals["biseparable"]
        else 0.0,
        "true_positive_rate": genuine_detected / genuine_total if genuine_total else 0.0,
        "true_positive_by_label": tpr_by_label,
        "totals": totals,
        "detections": detections,
    }


def _format_stats_table(summary: Dict[str, Dict[str, float]]) -> str:
    lines = ["label           count   mean    max     q95"]
    for label in sorted(summary):
        stats = summary[label]
        lines.append(
            f"{label:14s} {stats['count']:5d}  {stats['mean']:6.3f}  "
            f"{stats['max']:6.3f}  {stats['q95']:6.3f}"
        )
    return "\n".join(lines)


def _format_detection_table(results: dict) -> str:
    lines = ["True positive rates by label:"]
    for label, rate in sorted(results["true_positive_by_label"].items()):
        lines.append(f"  {label:14s}: {rate:.3f}")
    lines.append(
        f"False positive rate (separable):   {results['false_positive_rate_sep']:.3f}"
    )
    lines.append(
        f"False positive rate (biseparable): {results['false_positive_rate_biseparable']:.3f}"
    )
    lines.append(f"Overall genuine TPR: {results['true_positive_rate']:.3f}")
    return "\n".join(lines)


def run_baseline(d: int, n: int, seed: int, beta_mode: BetaMode, tol: float = 1e-9) -> None:
    samples = generate_samples(d=d, n_per_class=n, seed=seed)
    grouped = label_p_asym(samples)
    summary = summarize_p_asym(grouped)
    beta = estimate_beta(grouped, beta_mode)
    results = evaluate_witness(samples, beta=beta, tol=tol)

    counts = {label: stats["count"] for label, stats in summary.items()}
    print("Sample counts per family:")
    for name, count in sorted(counts.items()):
        print(f"  {name:12s}: {count}")

    print("\nPer-label p_asym statistics:")
    print(_format_stats_table(summary))

    print(f"\nUsing beta_mode={beta_mode}, beta={beta:.6f}, tol={tol}")
    print(_format_detection_table(results))


def main(argv: Iterable[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--d", type=int, default=3, help="local dimension (2 or 3)")
    parser.add_argument("--n", type=int, default=150, help="samples per class")
    parser.add_argument("--seed", type=int, default=1234, help="random seed")
    parser.add_argument(
        "--beta_mode",
        choices=["max_sep", "max_bisep", "q95_sep", "q95_bisep"],
        default="max_bisep",
        help="how to set the non-genuine bound beta",
    )
    parser.add_argument("--tol", type=float, default=1e-9, help="numerical tolerance")
    args = parser.parse_args(list(argv) if argv is not None else None)

    run_baseline(d=args.d, n=args.n, seed=args.seed, beta_mode=args.beta_mode, tol=args.tol)


if __name__ == "__main__":
    main()
