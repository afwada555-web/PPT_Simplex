"""Export LaTeX snippet for Young-sector multiplicities and entropy formulas."""
from __future__ import annotations

import argparse
import pathlib
import sys

PROJECT_ROOT = pathlib.Path(__file__).resolve().parents[1]
SRC_ROOT = PROJECT_ROOT / "src"
if str(SRC_ROOT) not in sys.path:
    sys.path.insert(0, str(SRC_ROOT))

from young_simplex.multiplicities import multiplicities_for

_PARTITIONS = ((4,), (3, 1), (2, 2), (2, 1, 1))


def _snippet(d: int = 3) -> str:
    records = multiplicities_for(d, _PARTITIONS)
    values = tuple(int(records[part].multiplicity) for part in _PARTITIONS)
    return rf"""\[
(m_{{4}},m_{{31}},m_{{22}},m_{{211}})=({values[0]},{values[1]},{values[2]},{values[3]})
\]

\[
S(\rho) = -\sum_{{\lambda}} w_{{\lambda}} \log\!\left(\frac{{w_{{\lambda}}}}{{m_{{\lambda}}}}\right),\qquad
\mathrm{{Tr}}\,\rho^2 = \sum_{{\lambda}} \frac{{w_{{\lambda}}^2}}{{m_{{\lambda}}}}.
\]

\[
S_\alpha(\rho) = \frac{{1}}{{1-\alpha}}\log\!\left(\sum_{{\lambda}} m_{{\lambda}}^{{1-\alpha}} w_{{\lambda}}^\alpha\right).
\]
"""


def main() -> None:
    parser = argparse.ArgumentParser(description="Export TeX snippet for multiplicities")
    parser.add_argument("--output", type=pathlib.Path, help="Optional output file", default=None)
    args = parser.parse_args()

    content = _snippet(d=3)
    if args.output is None:
        print(content)
    else:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(content)
        print(f"Wrote TeX snippet to {args.output}")


if __name__ == "__main__":
    main()
