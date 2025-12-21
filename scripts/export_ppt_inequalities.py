"""CLI for exporting PPT inequalities derived from reconstructed blocks."""
from __future__ import annotations

import argparse
import pathlib
import sys

PROJECT_ROOT = pathlib.Path(__file__).resolve().parents[1]
SYS_PATH_ROOT = PROJECT_ROOT / "src"
if str(SYS_PATH_ROOT) not in sys.path:
    sys.path.insert(0, str(SYS_PATH_ROOT))

from tex.export_inequalities import inequalities_to_latex
from verify import get_ppt_inequalities_for_cut


_SUPPORTED_CUTS = ["12|34", "1|234", "13|24"]


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description="Export PPT inequalities for the requested cut")
    parser.add_argument(
        "--cut",
        default="all",
        choices=_SUPPORTED_CUTS + ["all"],
        help="Which cut to export (or 'all')",
    )
    parser.add_argument(
        "--format",
        default="tex",
        choices=["tex", "txt"],
        help="Output format: TeX snippet or plain text",
    )
    return parser


def _cuts_from_args(args: argparse.Namespace) -> list[str]:
    return list(_SUPPORTED_CUTS) if args.cut == "all" else [args.cut]


def _print_inequalities(cut: str, fmt: str) -> None:
    inequalities = get_ppt_inequalities_for_cut(cut)
    print(f"=== PPT inequalities for cut {cut} ===")
    if fmt == "txt":
        for expr in inequalities:
            print(f"{expr} >= 0")
    else:
        print(inequalities_to_latex(inequalities))


def main() -> None:
    args = _build_parser().parse_args()
    cuts = _cuts_from_args(args)
    for idx, cut in enumerate(cuts):
        if idx:
            print()
        _print_inequalities(cut, args.format)


if __name__ == "__main__":
    main()
