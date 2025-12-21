from __future__ import annotations

import sympy as sp


def inequalities_to_latex(exprs: list[sp.Expr]) -> str:
    lines = [f"{sp.latex(expr)} \\ge 0" for expr in exprs]
    body = " \\\n".join(lines)
    return "\\begin{aligned}\n" + body + "\n\\end{aligned}"
