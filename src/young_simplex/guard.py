"""Exactness guards for reproducible verification scripts."""
from __future__ import annotations

from typing import Any, Iterable

import sympy as sp


class FloatDetectedError(AssertionError):
    """Raised when an unexpected ``sympy.Float`` is encountered."""


def _iter_items(payload: Any) -> Iterable[Any]:
    if isinstance(payload, dict):
        return payload.values()
    if isinstance(payload, (list, tuple, set)):
        return payload
    return ()


def ensure_no_float(expr: Any, context: str | None = None) -> None:
    """Raise if ``expr`` (recursively) contains a ``sympy.Float``."""

    if isinstance(expr, sp.MatrixBase):
        for item in expr:
            ensure_no_float(item, context=context)
        return

    if isinstance(expr, sp.Basic):
        if expr.has(sp.Float):
            label = f" in {context}" if context else ""
            raise FloatDetectedError(f"Float detected{label}: {expr}")
        return

    for item in _iter_items(expr):
        ensure_no_float(item, context=context)
