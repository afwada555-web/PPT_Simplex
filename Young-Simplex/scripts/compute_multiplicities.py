"""Compute Young-sector multiplicities for four qutrits exactly."""
from __future__ import annotations

import argparse
import pathlib
import sys
from typing import Iterable

import sympy as sp

PROJECT_ROOT = pathlib.Path(__file__).resolve().parents[1]
SRC_ROOT = PROJECT_ROOT / "src"
if str(SRC_ROOT) not in sys.path:
    sys.path.insert(0, str(SRC_ROOT))

from young_simplex.multiplicities import MultiplicityRecord, Partition, multiplicities_for
from young_simplex.youngsym.young_projectors_exact import build_projectors_exact

_PARTITIONS: tuple[Partition, ...] = ((4,), (3, 1), (2, 2), (2, 1, 1), (1, 1, 1, 1))


def _format_partition(part: Partition) -> str:
    return "[" + ",".join(str(x) for x in part) + "]"


def _fmt(x: sp.Expr, width: int = 12) -> str:
    return f"{str(sp.simplify(x)):>{width}}"


def _trace_via_projectors(d: int, partitions: Iterable[Partition]) -> dict[Partition, sp.Rational]:
    traces: dict[Partition, sp.Rational] = {}
    projectors = build_projectors_exact(d=d)
    label_map = {
        (4,): "4",
        (3, 1): "31",
        (2, 2): "22",
        (2, 1, 1): "211",
    }
    for part in partitions:
        label = label_map.get(part)
        if label is None:
            traces[part] = sp.Integer(0)
        else:
            traces[part] = sp.trace(projectors[label])
    return traces


def _print_table(records: dict[Partition, MultiplicityRecord], traces: dict[Partition, sp.Rational]) -> None:
    header = (
        "λ".ljust(8)
        + "f^λ (S₄)".rjust(12)
        + "dim_U(d)".rjust(14)
        + "m_λ".rjust(12)
        + "tr(P_λ)".rjust(12)
    )
    print(header)
    print("-" * len(header))
    for part, rec in records.items():
        trace_val = traces.get(part, sp.Integer(0))
        print(
            _format_partition(part).ljust(8)
            + _fmt(rec.symmetric_dim)
            + _fmt(rec.unitary_dim, width=14)
            + _fmt(rec.multiplicity)
            + _fmt(trace_val)
        )
    total = sum(rec.multiplicity for rec in records.values())
    print("-" * len(header))
    print(f"sum m_λ = {total}")


def main() -> None:
    parser = argparse.ArgumentParser(description="Compute Young-sector multiplicities")
    parser.add_argument("--d", type=int, default=3, help="Local dimension d")
    args = parser.parse_args()

    d = args.d
    records = multiplicities_for(d, _PARTITIONS)
    traces = _trace_via_projectors(d, _PARTITIONS)

    if d == 3:
        expected_total = 3 ** 4
        total = sum(rec.multiplicity for rec in records.values())
        if total != expected_total:
            raise SystemExit(f"Sanity check failed: total multiplicity {total} != {expected_total}")

    for part, rec in records.items():
        trace_val = traces.get(part, sp.Integer(0))
        if trace_val != rec.multiplicity:
            raise SystemExit(
                f"Trace mismatch for {part}: formula {rec.multiplicity} vs projector {trace_val}"
            )

    _print_table(records, traces)


if __name__ == "__main__":
    main()
