"""PPT inequality helpers for partially transposed Young projectors."""
from __future__ import annotations

from typing import Mapping, Sequence, Tuple

import sympy as sp


_LABEL_ORDER: Tuple[str, ...] = ("4", "31", "22", "211")


def _extract_weights(w: Mapping[str, float] | Sequence[float]) -> Tuple[float, float, float, float]:
    """Return weights ordered as (w4, w31, w22, w211).

    The helper accepts either a mapping keyed by irrep labels or a sequence
    following the canonical order ``("4", "31", "22", "211")``. If the
    ``"211"`` entry is absent from a mapping it is inferred from unit trace.
    """

    if isinstance(w, Mapping):
        w4 = float(w.get("4", 0.0))
        w31 = float(w.get("31", 0.0))
        w22 = float(w.get("22", 0.0))
        if "211" in w:
            w211 = float(w["211"])
        else:
            w211 = 1.0 - (w4 + w31 + w22)
        return w4, w31, w22, w211

    if len(w) != len(_LABEL_ORDER):
        raise ValueError(f"Expected {len(_LABEL_ORDER)} weights, received {len(w)}")

    return tuple(float(val) for val in w)  # type: ignore[return-value]


def _extract_weight_exprs(
    w: Mapping[str, sp.Expr] | Sequence[sp.Expr] | None = None,
) -> Tuple[sp.Expr, sp.Expr, sp.Expr, sp.Expr]:
    if isinstance(w, Mapping):
        w4 = sp.sympify(w.get("4", 0), rational=True)
        w31 = sp.sympify(w.get("31", 0), rational=True)
        w22 = sp.sympify(w.get("22", 0), rational=True)
        if "211" in w:
            w211 = sp.sympify(w["211"], rational=True)
        else:
            w211 = sp.Integer(1) - (w4 + w31 + w22)
        return w4, w31, w22, w211

    if w is None:
        return sp.symbols("w_4 w_31 w_22 w_211")

    if len(w) != len(_LABEL_ORDER):
        raise ValueError(f"Expected {len(_LABEL_ORDER)} weights, received {len(w)}")

    return tuple(sp.sympify(val, rational=True) for val in w)  # type: ignore[return-value]


def f_list(w: Mapping[str, float] | Sequence[float]) -> list[float]:
    """Return the seven PPT inequalities for the ``12|34`` partial transpose."""

    w4, w31, w22, _ = _extract_weight_exprs(w)
    return [float(expr) for expr in f_exprs((w4, w31, w22, sp.Integer(1) - (w4 + w31 + w22)))]


def f_exprs(w: Mapping[str, sp.Expr] | Sequence[sp.Expr] | None = None) -> list[sp.Expr]:
    w4, w31, w22, _ = _extract_weight_exprs(w)
    return [
        -15 * w22 + 4 * w31 + 24 * w4,
        3 * w22 - 2 * w31 + 6 * w4,
        5 * w22 + 2 * w31 + 2 * w4,
        5 * w22 + 2 * w31 + 2 * w4 - 2,
        w22 + 2 * w31 + w4 - 1,
        -w22 - 4 * w31 - 4 * w4 + 4,
        -5 * w22 - 4 * w31 - 5 * w4 + 5,
    ]


def g_list(w: Mapping[str, float] | Sequence[float]) -> list[float]:
    """Return the six PPT inequalities for the ``1|234`` partial transpose."""

    w4, w31, w22, _ = _extract_weight_exprs(w)
    return [float(expr) for expr in g_exprs((w4, w31, w22, sp.Integer(1) - (w4 + w31 + w22)))]


def g_exprs(w: Mapping[str, sp.Expr] | Sequence[sp.Expr] | None = None) -> list[sp.Expr]:
    w4, w31, w22, _ = _extract_weight_exprs(w)
    return [
        -w31 + 9 * w4,
        w31 + w4,
        15 * w22 + 8 * w31 + 6 * w4 - 6,
        -7 * w22 + 8 * w31 + 2 * w4 - 2,
        # Removed duplicate inequality: -7*w22 + 8*w31 + 2*w4 - 2
        -w22 - w31 - w4 + 1,
        -5 * w22 - 8 * w31 - 10 * w4 + 10,
    ]

