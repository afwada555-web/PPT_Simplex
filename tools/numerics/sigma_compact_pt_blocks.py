#!/usr/bin/env python3
"""Small-block proof of all seven partial-transpose inequalities.

For a cut X, partial transposition changes the diagonal U(3) action into

    conjugate(U) on X,  U on the complement.

The matrix mu_*^T_X therefore commutes with this mixed action.  Its positivity
is determined by its quadratic form on the highest-weight multiplicity spaces.
For 2|2 cuts these spaces have dimensions (1, 1, 4, 1, 2); for 1|3 cuts they
have dimensions (1, 3, 2, 3).

This script constructs integral highest-weight bases, compresses the exact
rational partial transposes to those spaces, and checks positive diagonal
entries in an exact Hermitian LDL* decomposition.  It writes the complete
small-block certificate to sigma_compact_pt_blocks.json.
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction
from functools import reduce
from itertools import product
from math import gcd, lcm
from pathlib import Path
from typing import Dict, Iterable, List, Sequence, Tuple

import numpy as np
import sympy as sy

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from tools.numerics.sigma_exact_counterexample import (
    herm_basis_exact,
    mu_exact,
    pt_pair,
    to_int_pair,
)


HERE = Path(__file__).resolve().parent
INPUT = HERE / "sigma_exact_counterexample_compact.json"
OUTPUT = HERE / "sigma_compact_pt_blocks.json"

TENSOR_BASIS: Tuple[Tuple[int, ...], ...] = tuple(product(range(3), repeat=4))
TENSOR_INDEX: Dict[Tuple[int, ...], int] = {
    word: index for index, word in enumerate(TENSOR_BASIS)
}
WEIGHT = {0: (1, 0), 1: (-1, 1), 2: (0, -1)}
GENERATORS = (
    (0, 0),
    (1, 1),
    (2, 2),
    (0, 1),
    (1, 0),
    (1, 2),
    (2, 1),
)


def cut_indices(cut: str) -> set[int]:
    return {int(label) - 1 for label in cut}


def dynkin_weight(word: Sequence[int], dual: set[int]) -> Tuple[int, int]:
    answer = [0, 0]
    for factor, letter in enumerate(word):
        sign = -1 if factor in dual else 1
        answer[0] += sign * WEIGHT[letter][0]
        answer[1] += sign * WEIGHT[letter][1]
    return answer[0], answer[1]


def irrep_dimension(weight: Tuple[int, int]) -> int:
    a, b = weight
    return (a + 1) * (b + 1) * (a + b + 2) // 2


def mixed_generator(cut: str, a: int, b: int) -> np.ndarray:
    """Infinitesimal E_ab for dual factors in X and primal factors outside X."""
    dual = cut_indices(cut)
    matrix = np.zeros((81, 81), dtype=object)
    for column, word_tuple in enumerate(TENSOR_BASIS):
        word = list(word_tuple)
        for factor, letter in enumerate(word):
            if factor in dual:
                source, target, sign = a, b, -1  # -E_ba on the dual
            else:
                source, target, sign = b, a, 1   # E_ab on the primal
            if letter == source:
                image = word.copy()
                image[factor] = target
                matrix[TENSOR_INDEX[tuple(image)], column] += sign
    return matrix


def primitive_integer_vector(vector: sy.Matrix) -> List[int]:
    denominator = reduce(lcm, (int(entry.q) for entry in vector), 1)
    values = [int(entry * denominator) for entry in vector]
    divisor = reduce(gcd, (abs(value) for value in values if value), 0) or 1
    values = [value // divisor for value in values]
    if next(value for value in values if value) < 0:
        values = [-value for value in values]
    return values


def highest_weight_spaces(cut: str) -> List[Dict[str, object]]:
    """Integral bases for the mixed U(3) highest-weight spaces."""
    dual = cut_indices(cut)
    weight_groups: Dict[Tuple[int, int], List[int]] = {}
    for index, word in enumerate(TENSOR_BASIS):
        weight_groups.setdefault(dynkin_weight(word, dual), []).append(index)

    spaces: List[Dict[str, object]] = []
    for weight, indices in sorted(weight_groups.items(), reverse=True):
        if weight[0] < 0 or weight[1] < 0:
            continue

        # Stack the two simple-root raising maps E_01 and E_12.
        raising = sy.zeros(162, len(indices))
        for column, tensor_index in enumerate(indices):
            word = list(TENSOR_BASIS[tensor_index])
            for root in (0, 1):
                row_offset = 81 * root
                for factor, letter in enumerate(word):
                    if factor in dual:
                        source, target, sign = root, root + 1, -1
                    else:
                        source, target, sign = root + 1, root, 1
                    if letter == source:
                        image = word.copy()
                        image[factor] = target
                        raising[
                            row_offset + TENSOR_INDEX[tuple(image)], column
                        ] += sign

        nullspace = raising.nullspace()
        if not nullspace:
            continue

        columns = [primitive_integer_vector(vector) for vector in nullspace]
        coordinate_basis = sy.Matrix.hstack(
            *(sy.Matrix(column) for column in columns)
        )
        if coordinate_basis.cols > 1:
            coordinate_basis = coordinate_basis.T.lll().T

        q_basis = np.zeros((81, coordinate_basis.cols), dtype=object)
        ket_vectors: List[List[Dict[str, object]]] = []
        for column in range(coordinate_basis.cols):
            terms: List[Dict[str, object]] = []
            for row, tensor_index in enumerate(indices):
                coefficient = int(coordinate_basis[row, column])
                q_basis[tensor_index, column] = coefficient
                if coefficient:
                    terms.append(
                        {
                            "coefficient": coefficient,
                            "ket": "".join(map(str, TENSOR_BASIS[tensor_index])),
                        }
                    )
            ket_vectors.append(terms)

        if not (raising * coordinate_basis).is_zero_matrix:
            raise RuntimeError(f"highest-weight equations failed for {cut}, {weight}")

        spaces.append(
            {
                "weight": weight,
                "irrep_dimension": irrep_dimension(weight),
                "multiplicity": coordinate_basis.cols,
                "q_basis": q_basis,
                "ket_vectors": ket_vectors,
            }
        )
    return spaces


def common_gcd(*matrices: np.ndarray) -> int:
    values: List[int] = []
    for matrix in matrices:
        values.extend(abs(int(entry)) for entry in matrix.flat if entry)
    return reduce(gcd, values, 0) or 1


def divide_integer_matrix(matrix: np.ndarray, divisor: int) -> np.ndarray:
    return np.vectorize(lambda value: int(value) // divisor, otypes=[object])(
        matrix
    )


def matrix_strings(matrix: sy.Matrix) -> List[List[str]]:
    return [
        [str(sy.simplify(matrix[row, column])) for column in range(matrix.cols)]
        for row in range(matrix.rows)
    ]


def hermitian_ldl(matrix: sy.Matrix) -> Tuple[sy.Matrix, List[sy.Expr]]:
    """Exact unit-lower-triangular LDL* decomposition."""
    size = matrix.rows
    lower = sy.eye(size)
    diagonal: List[sy.Expr] = []
    for pivot in range(size):
        value = sy.simplify(
            matrix[pivot, pivot]
            - sum(
                lower[pivot, previous]
                * diagonal[previous]
                * sy.conjugate(lower[pivot, previous])
                for previous in range(pivot)
            )
        )
        diagonal.append(value)
        for row in range(pivot + 1, size):
            numerator = sy.simplify(
                matrix[row, pivot]
                - sum(
                    lower[row, previous]
                    * diagonal[previous]
                    * sy.conjugate(lower[pivot, previous])
                    for previous in range(pivot)
                )
            )
            lower[row, pivot] = sy.simplify(numerator / value)

    reconstructed = sy.simplify(
        lower * sy.diag(*diagonal) * sy.conjugate(lower.T)
    )
    if reconstructed != matrix:
        raise RuntimeError("LDL* reconstruction failed")
    return lower, diagonal


def verify_mixed_invariance(
    cut: str, real_matrix: np.ndarray, imag_matrix: np.ndarray
) -> bool:
    for a, b in GENERATORS:
        generator = mixed_generator(cut, a, b)
        if not np.all(real_matrix @ generator == generator @ real_matrix):
            return False
        if not np.all(imag_matrix @ generator == generator @ imag_matrix):
            return False
    return True


def main() -> None:
    certificate = json.loads(INPUT.read_text())
    coefficients = np.array(
        [Fraction(value) for value in certificate["c_r"]], dtype=object
    )
    mu_real, mu_imag = mu_exact(coefficients, herm_basis_exact())

    report: Dict[str, object] = {
        "description": (
            "Highest-weight small-block LDL* proof for all seven partial "
            "transposes of the compact counterexample"
        ),
        "source_certificate": INPUT.name,
        "cuts": {},
        "all_positive": True,
    }

    for cut in certificate["cuts"]:
        pt_real, pt_imag = pt_pair(mu_real, mu_imag, cut)
        integer_real, integer_imag, denominator = to_int_pair(pt_real, pt_imag)
        invariant = verify_mixed_invariance(cut, integer_real, integer_imag)
        if not invariant:
            raise RuntimeError(f"mixed U(3) invariance failed for cut {cut}")

        spaces = highest_weight_spaces(cut)
        total_dimension = sum(
            int(space["irrep_dimension"]) * int(space["multiplicity"])
            for space in spaces
        )
        if total_dimension != 81:
            raise RuntimeError(f"incomplete highest-weight list for cut {cut}")

        cut_report: Dict[str, object] = {
            "type": "2|2" if len(cut) == 2 else "1|3",
            "denominator": denominator,
            "mixed_invariance_verified": invariant,
            "dimension_sum": total_dimension,
            "blocks": [],
            "positive": True,
        }

        for space in spaces:
            q_basis = space["q_basis"]
            block_real = q_basis.T @ integer_real @ q_basis
            block_imag = q_basis.T @ integer_imag @ q_basis
            divisor = common_gcd(block_real, block_imag)
            block_real = divide_integer_matrix(block_real, divisor)
            block_imag = divide_integer_matrix(block_imag, divisor)
            size = int(space["multiplicity"])
            block = sy.Matrix(
                size,
                size,
                lambda row, column: (
                    sy.Integer(block_real[row, column])
                    + sy.I * sy.Integer(block_imag[row, column])
                ),
            )
            if block != sy.conjugate(block.T):
                raise RuntimeError(f"non-Hermitian block for cut {cut}")

            lower, diagonal = hermitian_ldl(block)
            positive = all(value.is_positive is True for value in diagonal)
            cut_report["positive"] = bool(cut_report["positive"] and positive)
            report["all_positive"] = bool(report["all_positive"] and positive)

            cut_report["blocks"].append(
                {
                    "highest_weight": list(space["weight"]),
                    "irrep_dimension": space["irrep_dimension"],
                    "multiplicity": size,
                    "positive_scale": f"{divisor}/{denominator}",
                    "normalized_real": [
                        [int(block_real[row, column]) for column in range(size)]
                        for row in range(size)
                    ],
                    "normalized_imag": [
                        [int(block_imag[row, column]) for column in range(size)]
                        for row in range(size)
                    ],
                    "ldl_lower": matrix_strings(lower),
                    "ldl_diagonal": [str(value) for value in diagonal],
                    "positive": positive,
                    "ket_vectors": space["ket_vectors"],
                }
            )

        report["cuts"][cut] = cut_report
        signature = [
            f"{block['highest_weight']}:{block['multiplicity']}"
            for block in cut_report["blocks"]
        ]
        print(
            f"T_{cut}: {cut_report['type']}, blocks "
            f"{', '.join(signature)}, all LDL* pivots positive: "
            f"{cut_report['positive']}"
        )

    OUTPUT.write_text(json.dumps(report, indent=2) + "\n")
    if not report["all_positive"]:
        raise SystemExit("SMALL-BLOCK PARTIAL-TRANSPOSE CERTIFICATE FAILED")
    print(f"SMALL-BLOCK PARTIAL-TRANSPOSE CERTIFICATE VALID -> {OUTPUT}")


if __name__ == "__main__":
    main()
