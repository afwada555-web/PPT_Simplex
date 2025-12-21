"""Symbolic redundancy check for the det[26] determinant on cut 13|24."""
from __future__ import annotations

import logging
from dataclasses import dataclass
from typing import Iterable, List, Sequence

import sympy as sp

from young_simplex.guard import ensure_no_float
from young_simplex.inequalities.verify_ineqs import (
    W22,
    W31,
    W4,
    _normalize_scalar_block_expr,
)
from young_simplex.verify import get_blocks_for_cut


W211 = sp.symbols("w211")


@dataclass(frozen=True)
class ScalarBlock:
    """A normalized scalar block entry and its multiplicity."""

    index: int
    multiplicity: int
    expr: sp.Expr


@dataclass(frozen=True)
class ImplicationCertificate:
    """Summary showing why det[26] negativity implies a scalar violation."""

    L: sp.Expr
    det26: sp.Expr
    scalar_blocks: Sequence[ScalarBlock]
    multiples_of_L: Sequence[tuple[ScalarBlock, sp.Rational]]
    multiples_of_L_minus_2: Sequence[tuple[ScalarBlock, sp.Rational]]


_DEF_LINEAR_FORM = 5 * W22 + 2 * W31 + 2 * W4


def _normalize(expr: sp.Expr) -> sp.Expr:
    """Eliminate ``w211`` via the Young simplex constraint and simplify."""

    ensure_no_float(expr, context="det26 normalization input")
    mapped = expr.subs({W211: 1 - W4 - W31 - W22})
    mapped = sp.together(sp.cancel(sp.simplify(mapped)))
    mapped = sp.factor(mapped)
    ensure_no_float(mapped, context="det26 normalization result")
    return mapped


def _scale_if_multiple(expr: sp.Expr, target: sp.Expr) -> sp.Rational | None:
    """Return the rational scale if ``expr`` is a multiple of ``target``."""

    ratio = sp.together(sp.cancel(expr / target))
    ensure_no_float(ratio, context="multiple ratio")
    if ratio.is_Rational or isinstance(ratio, int):
        return sp.Rational(ratio)

    # fallback: polynomial proportionality over QQ
    gens = (W22, W31, W4)
    try:
        P = sp.Poly(sp.expand(expr), *gens, domain=sp.QQ)
        Q = sp.Poly(sp.expand(target), *gens, domain=sp.QQ)
    except Exception:
        return None
    if Q.is_zero:
        return None

    Pd = P.as_dict()
    Qd = Q.as_dict()
    # pick a nonzero term in Q to determine scale
    key = next(iter(Qd.keys()))
    qc = Qd[key]
    pc = Pd.get(key, sp.Integer(0))
    scale = sp.Rational(pc, qc)

    # verify proportionality for all terms
    for k in set(Pd.keys()) | set(Qd.keys()):
        if Pd.get(k, 0) != scale * Qd.get(k, 0):
            return None
    return scale


def scalar_blocks_for_crossing() -> List[ScalarBlock]:
    """Enumerate and normalize scalar diagonal entries for the 13|24 cut.

    Includes:
      - 1x1 blocks
      - diagonal entries of diagonal blocks (size >= 2)
    """

    blocks = get_blocks_for_cut("13|24", block_mode="struct")
    scalars: list[ScalarBlock] = []
    running_index = 1

    def _is_diagonal_fast(M: sp.MatrixBase) -> bool:
        if M.rows != M.cols:
            return False
        if M.is_diagonal() is True:
            return True
        # fallback: exact-zero check (fast, no simplify)
        for i in range(M.rows):
            for j in range(M.cols):
                if i != j and M[i, j] != 0:
                    return False
        return True

    for blk in blocks:
        M = blk.matrix

        # 1x1 はそのまま
        if M.shape == (1, 1):
            raw_expr = M[0, 0]
            ensure_no_float(raw_expr, context="scalar block raw entry 13|24")
            normalized = _normalize_scalar_block_expr(raw_expr)
            scalars.append(
                ScalarBlock(
                    index=running_index,
                    multiplicity=blk.multiplicity,
                    expr=normalized,
                )
            )
            running_index += 1
            continue

        # 対角ブロックなら対角成分を全部スカラー候補にする
        if _is_diagonal_fast(M):
            for k in range(M.rows):
                raw_expr = M[k, k]
                ensure_no_float(raw_expr, context="diag scalar raw entry 13|24")
                normalized = _normalize_scalar_block_expr(raw_expr)
                scalars.append(
                    ScalarBlock(
                        index=running_index,
                        multiplicity=blk.multiplicity,
                        expr=normalized,
                    )
                )
                running_index += 1

    return scalars


def det26_certificate() -> ImplicationCertificate:
    """Assemble the ingredients used in the det[26] implication proof."""

    scalars = scalar_blocks_for_crossing()
    L = _normalize(_DEF_LINEAR_FORM)
    det26 = _normalize((L * (L - 2)) / sp.Integer(3240))

    multiples_L: list[tuple[ScalarBlock, sp.Rational]] = []
    multiples_L_minus_2: list[tuple[ScalarBlock, sp.Rational]] = []

    for scalar in scalars:
        scale_L = _scale_if_multiple(scalar.expr, L)
        if scale_L is not None:
            multiples_L.append((scalar, scale_L))

        scale_L_minus_2 = _scale_if_multiple(scalar.expr, L - 2)
        if scale_L_minus_2 is not None:
            multiples_L_minus_2.append((scalar, scale_L_minus_2))

    return ImplicationCertificate(
        L=L,
        det26=det26,
        scalar_blocks=tuple(scalars),
        multiples_of_L=tuple(multiples_L),
        multiples_of_L_minus_2=tuple(multiples_L_minus_2),
    )


def log_det26_implication(
    logger: logging.Logger,
    *,
    sample_points: Iterable[tuple[sp.Rational, sp.Rational, sp.Rational]] | None = None,
) -> None:
    """Emit logging output that certifies det[26] negativity is redundant."""

    cert = det26_certificate()

    logger.info("[det26] linear form L(w) = %s", cert.L)
    logger.info("[det26] determinant det[26](w) = %s", cert.det26)
    logger.info("[det26] scalar blocks after w211 elimination:")
    for scalar in cert.scalar_blocks:
        logger.info(
            "  s%-3d mult=%-3d expr=%s", scalar.index, scalar.multiplicity, scalar.expr
        )

    logger.info("[det26] scalars proportional to L(w):")
    if cert.multiples_of_L:
        for scalar, scale in cert.multiples_of_L:
            logger.info("  s%-3d scale=%s expr=%s", scalar.index, scale, scalar.expr)
    else:
        logger.info("  (none)")

    logger.info("[det26] scalars proportional to L(w)-2:")
    if cert.multiples_of_L_minus_2:
        for scalar, scale in cert.multiples_of_L_minus_2:
            logger.info("  s%-3d scale=%s expr=%s", scalar.index, scale, scalar.expr)
    else:
        logger.info("  (none)")

    negative_triggers: list[tuple[str, ScalarBlock, sp.Rational]] = []
    for scalar, scale in cert.multiples_of_L:
        if scale < 0:
            negative_triggers.append(("L>0", scalar, scale))
    for scalar, scale in cert.multiples_of_L_minus_2:
        if scale > 0:
            negative_triggers.append(("L-2<0", scalar, scale))

    if not negative_triggers:
        raise AssertionError("No scalar block flips sign when det[26] < 0")

    logger.info(
        "[det26] implication: det[26](w) < 0 (i.e., 0 < L(w) < 2) forces at least one scalar block below zero."
    )
    for reason, scalar, scale in negative_triggers:
        logger.info(
            "  witness: s%-3d (mult=%d) = (%s) * %s -> negative because %s",
            scalar.index,
            scalar.multiplicity,
            scale,
            "L(w)" if reason == "L>0" else "(L(w)-2)",
            "L(w) > 0" if reason == "L>0" else "L(w) - 2 < 0",
        )

    if sample_points:
        logger.info("[det26] numeric sanity checks (exact rationals):")
        for idx, (w4, w31, w22) in enumerate(sample_points, start=1):
            w211 = sp.Rational(1) - w4 - w31 - w22
            L_val = sp.simplify(cert.L.subs({W4: w4, W31: w31, W22: w22}))
            det_val = sp.simplify(cert.det26.subs({W4: w4, W31: w31, W22: w22}))
            scalar_evals = [
                scalar.expr.subs({W4: w4, W31: w31, W22: w22})
                for scalar, _ in cert.multiples_of_L
            ] + [
                scalar.expr.subs({W4: w4, W31: w31, W22: w22})
                for scalar, _ in cert.multiples_of_L_minus_2
            ]
            logger.info(
                "  sample %d: (w4,w31,w22,w211)=(%s,%s,%s,%s) -> L=%s det[26]=%s min_scalar=%s",
                idx,
                w4,
                w31,
                w22,
                w211,
                L_val,
                det_val,
                min(scalar_evals),
            )


def default_sample_points() -> list[tuple[sp.Rational, sp.Rational, sp.Rational]]:
    """Return a small set of rational samples with ``0 < L(w) < 2``."""

    return [
        (sp.Rational(1, 5), sp.Rational(1, 5), sp.Rational(1, 10)),
        (sp.Rational(2, 9), sp.Rational(1, 9), sp.Rational(1, 9)),
    ]


__all__ = [
    "ImplicationCertificate",
    "ScalarBlock",
    "default_sample_points",
    "det26_certificate",
    "log_det26_implication",
    "scalar_blocks_for_crossing",
]
