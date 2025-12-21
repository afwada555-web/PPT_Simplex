from __future__ import annotations

"""Utilities for building lightweight LaTeX reports.

The :class:`LatexReport` class records symbolic and numerical computations
and serialises them as a self-contained ``.tex`` document. It intentionally
avoids any external dependencies beyond ``sympy`` and ``numpy`` so reports can
be generated in minimal environments.

Public API additions:
- ``add_paragraph`` for escaped text blocks.
- ``add_table`` for booktabs-formatted tables.
- ``add_align`` for multi-line aligned equations.
"""

from dataclasses import dataclass, field
from pathlib import Path
from typing import Iterable, List, Sequence

try:  # Optional dependency; imported lazily in methods.
    import sympy as sp
except Exception:  # pragma: no cover - handled by runtime checks
    sp = None  # type: ignore

try:
    import numpy as np
except Exception:  # pragma: no cover - handled by runtime checks
    np = None  # type: ignore


@dataclass
class LatexReport:
    """Collect LaTeX snippets into a single document."""

    title: str
    _body: List[str] = field(default_factory=list)

    def add_section(self, name: str) -> None:
        self._body.append(f"\\section{{{name}}}")

    def add_text(self, text: str) -> None:
        self._body.append(text)

    def add_paragraph(self, text: str, escape: bool = True) -> None:
        """Add a paragraph of text, escaping LaTeX special characters by default."""

        self._body.append(self._escape_latex(text) if escape else text)

    def add_equation(self, lhs_tex: str, rhs_tex: str, label: str | None = None) -> None:
        if label:
            self._body.append(rf"\begin{{equation}}\label{{{label}}} {lhs_tex} = {rhs_tex} \end{{equation}}")
        else:
            self._body.append(rf"\begin{{equation*}} {lhs_tex} = {rhs_tex} \end{{equation*}}")

    def add_align(self, lines: Sequence[str], label: str | None = None, starred: bool = True) -> None:
        """Add an ``align``/``align*`` environment containing the provided lines."""

        if not lines:
            return
        use_star = starred and label is None
        environment = "align*" if use_star else "align"
        rendered_lines = list(lines)
        if label is not None:
            rendered_lines[-1] = rendered_lines[-1] + rf" \label{{{label}}}"
        joined = r" \\ ".join(rendered_lines)
        self._body.append(rf"\begin{{{environment}}} {joined} \end{{{environment}}}")

    def add_sympy(self, name: str, expr: sp.Expr | sp.MatrixBase, label: str | None = None) -> None:
        if sp is None:
            raise ImportError("sympy is required for rendering symbolic expressions")
        rhs = sp.latex(expr)
        lhs = name
        self.add_equation(lhs, rhs, label=label)

    def add_numpy(
        self,
        name: str,
        arr,
        label: str | None = None,
        max_rows: int = 12,
        max_cols: int = 12,
    ) -> None:
        if np is None:
            raise ImportError("numpy is required for rendering array values")
        matrix_tex = self._numpy_to_latex(np.asarray(arr), max_rows=max_rows, max_cols=max_cols)
        self.add_equation(name, matrix_tex, label=label)

    def add_value(self, name: str, value: float, fmt: str = ".6g") -> None:
        formatted = format(value, fmt)
        lhs = self._format_identifier_for_math(name)
        self.add_equation(lhs, formatted)

    def add_table(
        self,
        headers: Sequence[str],
        rows: Iterable[Sequence[object]],
        caption: str | None = None,
        label: str | None = None,
        align: str | None = None,
        escape: bool = True,
    ) -> None:
        """Add a booktabs-formatted table centered on the page."""

        col_spec = align if align is not None else "l" * len(headers)
        escaped_headers = [self._escape_latex(h) if escape else h for h in headers]
        escaped_rows = [
            [self._escape_latex(str(cell)) if escape else str(cell) for cell in row] for row in rows
        ]
        lines: List[str] = [r"\begin{center}", rf"\begin{{tabular}}{{{col_spec}}}", r"\toprule"]
        lines.append(" & ".join(escaped_headers) + r" \\")
        lines.append(r"\midrule")
        for row in escaped_rows:
            lines.append(" & ".join(row) + r" \\")
        lines.append(r"\bottomrule")
        lines.append(r"\end{tabular}")
        if caption:
            caption_text = self._escape_latex(caption) if escape else caption
            lines.append(rf"\caption{{{caption_text}}}")
        if label:
            lines.append(rf"\label{{{label}}}")
        lines.append(r"\end{center}")
        self._body.append("\n".join(lines))

    def write(self, path: Path) -> None:
        header = [
            r"\documentclass{article}",
            r"\usepackage{amsmath}",
            r"\usepackage{amssymb}",
            r"\usepackage{booktabs}",
            r"\usepackage[margin=1in]{geometry}",
            r"\begin{document}",
            rf"\title{{{self.title}}}",
            r"\maketitle",
        ]
        footer = [r"\end{document}"]
        contents = "\n\n".join(header + self._body + footer)
        path = Path(path)
        path.write_text(contents, encoding="utf-8")

    @staticmethod
    def _escape_latex(text: str) -> str:
        """Escape LaTeX special characters in text content."""

        replacements = {
            "\\": r"\textbackslash{}",
            "{": r"\{",
            "}": r"\}",
            "_": r"\_",
            "%": r"\%",
            "&": r"\&",
            "#": r"\#",
            "$": r"\$",
            "^": r"\^{}",
            "~": r"\~{}",
        }
        escaped_chars: List[str] = []
        for ch in text:
            escaped_chars.append(replacements.get(ch, ch))
        return "".join(escaped_chars)

    @staticmethod
    def _format_identifier_for_math(name: str) -> str:
        """Render identifiers like ``p_asym_12`` as ``p_{\\mathrm{asym},12}``."""

        if "_" not in name:
            return name
        parts = name.split("_")
        base = parts[0]
        if len(parts) == 1:
            return base
        subscript_parts: List[str] = []
        for token in parts[1:]:
            if token.isdigit():
                subscript_parts.append(token)
            else:
                subscript_parts.append(rf"\mathrm{{{token}}}")
        subscript = ",".join(subscript_parts)
        return rf"{base}_{{{subscript}}}"

    @staticmethod
    def _numpy_to_latex(arr: np.ndarray, max_rows: int, max_cols: int) -> str:
        if sp is None:
            raise ImportError("sympy is required for rendering numpy arrays")
        if arr.ndim == 1:
            arr = arr.reshape(1, -1)
        rows, cols = arr.shape
        display_rows = min(rows, max_rows)
        row_strings: List[str] = []
        for r in range(display_rows):
            entries: List[str] = []
            for c in range(min(cols, max_cols)):
                entries.append(sp.latex(sp.nsimplify(arr[r, c], rational=False)))
            if cols > max_cols:
                entries.append(r"\cdots")
            row_strings.append(" & ".join(entries))
        if rows > max_rows:
            row_strings.append(r"\vdots")
        body = r" \\ ".join(row_strings)
        return rf"\begin{{bmatrix}} {body} \end{{bmatrix}}"
