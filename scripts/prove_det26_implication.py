"""Log the redundancy of det[26] for the 13|24 cut."""
from __future__ import annotations

import argparse
import logging
import sys

import sympy as sp

sys.path.insert(0, "src")

from young_simplex.inequalities.det26_implication import (  # noqa: E402
    default_sample_points,
    log_det26_implication,
)


class _RationalList(argparse.Action):
    """Parse comma-separated rationals into ``sp.Rational`` instances."""

    def __call__(self, parser, namespace, values, option_string=None):  # type: ignore[override]
        rationals: list[tuple[sp.Rational, sp.Rational, sp.Rational]] = []
        for chunk in values:
            try:
                w4_s, w31_s, w22_s = chunk.split(",")
            except ValueError as exc:  # pragma: no cover - argparse already guards
                raise argparse.ArgumentError(self, "Expected comma-separated triplets") from exc
            rationals.append(
                (
                    sp.Rational(w4_s),
                    sp.Rational(w31_s),
                    sp.Rational(w22_s),
                )
            )
        setattr(namespace, self.dest, rationals)


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description=(
            "Show that det[26](w) for cut 13|24 can only be negative when a scalar block "
            "has already left the PPT region."
        )
    )
    parser.add_argument(
        "--samples",
        nargs="*",
        action=_RationalList,
        metavar="w4,w31,w22",
        help=(
            "Optional rational sample points (no spaces) used for a sanity check. "
            "Each triple must satisfy 0 < L(w) < 2 and w4+w31+w22 <= 1."
        ),
    )
    parser.add_argument(
        "--no-samples",
        action="store_true",
        help="Skip numeric sanity checks and only emit symbolic implications.",
    )
    parser.add_argument(
        "--log-level",
        default="INFO",
        choices=["DEBUG", "INFO", "WARNING", "ERROR", "CRITICAL"],
        help="Logging verbosity",
    )
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = _build_parser()
    args = parser.parse_args(argv)

    logger = logging.getLogger("det26")
    logger.setLevel(getattr(logging, args.log_level))
    handler = logging.StreamHandler()
    handler.setFormatter(logging.Formatter("%(message)s"))
    logger.handlers[:] = [handler]

    samples = [] if args.no_samples else (args.samples if args.samples is not None else default_sample_points())
    log_det26_implication(logger, sample_points=samples)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
