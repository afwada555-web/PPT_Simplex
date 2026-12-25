#!/usr/bin/env python3
"""Exact certificate for a fixed-Young-weight family of full-PPT GME states.

The compact counterexample mu_* lies in the affine space

    A_V = {mu(c): range(mu(c)) is contained in V, Tr(mu(c)) = 1}.

The coefficient parametrization of A_V has seven tangent parameters and one
group-algebra gauge direction, hence its image in operator space is
six-dimensional.  The four Young weights have three independent derivatives
on this image.  Their common level set through mu_* is therefore
three-dimensional.

This script constructs three exact rational tangent directions which

* preserve the range condition and trace,
* preserve all four Young weights, and
* are independent as operators.

It then finds a dyadic cube around mu_* and verifies every one of its eight
vertices by exact highest-weight LDL* decompositions.  Positivity of the whole
cube follows from convexity.  The range obstruction from the manuscript then
shows that every point in the cube is genuinely multipartite entangled.
"""

from __future__ import annotations

import itertools
import json
import sys
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

import numpy as np
import sympy as sy

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from tools.numerics.sigma_compact_pt_blocks import (
    common_gcd,
    divide_integer_matrix,
    hermitian_ldl,
    highest_weight_spaces,
    matrix_strings,
    primitive_integer_vector,
)
from tools.numerics.sigma_exact_counterexample import (
    S4,
    exact_pi,
    exact_slice,
    herm_basis_exact,
    mu_exact,
    perm_index_map,
    pt_pair,
    to_int_pair,
)


HERE = Path(__file__).resolve().parent
INPUT = HERE / "sigma_exact_counterexample_compact.json"
OUTPUT = HERE / "sigma_fixed_young_family.json"
YOUNG_LABELS = ("4", "31", "22", "211")
CHARACTERS = {
    "4": {(): 1, (2,): 1, (2, 2): 1, (3,): 1, (4,): 1},
    "31": {(): 3, (2,): 1, (2, 2): -1, (3,): 0, (4,): -1},
    "22": {(): 2, (2,): 0, (2, 2): 2, (3,): -1, (4,): 0},
    "211": {(): 3, (2,): -1, (2, 2): -1, (3,): 0, (4,): 1},
}
SPECHT_DIMENSIONS = {"4": 1, "31": 3, "22": 2, "211": 3}


def fraction_array(matrix: sy.Matrix) -> np.ndarray:
    return np.array(
        [
            [
                Fraction(int(matrix[row, column].p), int(matrix[row, column].q))
                for column in range(matrix.cols)
            ]
            for row in range(matrix.rows)
        ],
        dtype=object,
    )


def sympy_matrix(matrix: np.ndarray) -> sy.Matrix:
    return sy.Matrix(
        [
            [
                sy.Rational(value.numerator, value.denominator)
                for value in matrix[row]
            ]
            for row in range(matrix.shape[0])
        ]
    )


def cycle_type(permutation: Sequence[int]) -> Tuple[int, ...]:
    seen: set[int] = set()
    cycles: List[int] = []
    for start in range(4):
        if start in seen:
            continue
        current = start
        length = 0
        while current not in seen:
            seen.add(current)
            current = permutation[current]
            length += 1
        if length > 1:
            cycles.append(length)
    return tuple(sorted(cycles))


def young_weight(real_matrix: np.ndarray, label: str) -> Fraction:
    """Return Tr(P_label mu) from the exact real part of mu."""
    total = Fraction(0)
    for permutation in S4:
        character = CHARACTERS[label][cycle_type(permutation)]
        if not character:
            continue
        index_map = perm_index_map(permutation)
        total += character * sum(
            real_matrix[row, index_map[row]] for row in range(81)
        )
    return Fraction(SPECHT_DIMENSIONS[label], 24) * total


def young_weights(real_matrix: np.ndarray) -> List[Fraction]:
    return [young_weight(real_matrix, label) for label in YOUNG_LABELS]


def operator_coordinates(
    real_directions: Sequence[np.ndarray],
    imag_directions: Sequence[np.ndarray],
) -> Tuple[int, Tuple[int, ...], sy.Matrix]:
    """Find a small exact coordinate minor spanning the operator directions."""
    width = len(real_directions)
    rows: List[List[sy.Rational]] = []
    rank = 0
    for components in (real_directions, imag_directions):
        for index in range(81 * 81):
            candidate = [
                components[column].flat[index] for column in range(width)
            ]
            if not any(candidate):
                continue
            sympy_candidate = [
                sy.Rational(value.numerator, value.denominator)
                for value in candidate
            ]
            trial = sy.Matrix(rows + [sympy_candidate])
            trial_rank = trial.rank()
            if trial_rank > rank:
                rows.append(sympy_candidate)
                rank = trial_rank
                if rank == width:
                    break
        if rank == width:
            break
    coordinate_matrix = sy.Matrix(rows)
    _, pivot_columns = coordinate_matrix.rref()
    return rank, pivot_columns, coordinate_matrix


def fixed_weight_directions(
    slice_basis: np.ndarray,
    basis: Sequence[Dict[str, object]],
) -> Tuple[np.ndarray, Dict[str, object]]:
    """Return three normalized y-directions preserving all Young weights."""
    real_directions: List[np.ndarray] = []
    imag_directions: List[np.ndarray] = []
    derivative_columns: List[List[Fraction]] = []
    for column in range(slice_basis.shape[1]):
        real_matrix, imag_matrix = mu_exact(slice_basis[:, column], basis)
        real_directions.append(real_matrix)
        imag_directions.append(imag_matrix)
        derivative_columns.append(young_weights(real_matrix))

    weight_derivative = sy.Matrix(
        [
            [
                sy.Rational(value.numerator, value.denominator)
                for value in derivative_columns[column]
            ]
            for column in range(slice_basis.shape[1])
        ]
    ).T
    nullspace = weight_derivative.nullspace()
    fixed_parameter_basis = sy.Matrix.hstack(*nullspace)

    operator_dimension, _, operator_minor = operator_coordinates(
        real_directions, imag_directions
    )

    fixed_real_directions: List[np.ndarray] = []
    fixed_imag_directions: List[np.ndarray] = []
    for column in range(fixed_parameter_basis.cols):
        parameter_direction = np.array(
            [
                Fraction(
                    int(fixed_parameter_basis[row, column].p),
                    int(fixed_parameter_basis[row, column].q),
                )
                for row in range(fixed_parameter_basis.rows)
            ],
            dtype=object,
        )
        coefficient_direction = slice_basis @ parameter_direction
        real_matrix, imag_matrix = mu_exact(coefficient_direction, basis)
        fixed_real_directions.append(real_matrix)
        fixed_imag_directions.append(imag_matrix)
    fixed_dimension, pivot_columns, fixed_minor = operator_coordinates(
        fixed_real_directions, fixed_imag_directions
    )
    if len(pivot_columns) != 3:
        raise RuntimeError(
            f"expected a 3-dimensional fixed-weight operator space, "
            f"found {len(pivot_columns)}"
        )
    selected = fixed_parameter_basis[:, list(pivot_columns)]

    # Normalize each direction so max_k |delta c_k| = 1 in the fixed
    # Hermitian permutation basis.  This keeps the certified cube scale
    # interpretable while preserving rationality.
    slice_sympy = sympy_matrix(slice_basis)
    normalized_columns: List[sy.Matrix] = []
    for column in range(selected.cols):
        direction = selected[:, column]
        coefficient_direction = slice_sympy * direction
        maximum = max(abs(value) for value in coefficient_direction)
        normalized_columns.append(sy.simplify(direction / maximum))
    normalized = sy.Matrix.hstack(*normalized_columns)

    normalized_coefficients = slice_sympy * normalized
    normalized_real: List[np.ndarray] = []
    normalized_imag: List[np.ndarray] = []
    for column in range(normalized.cols):
        direction = np.array(
            [
                Fraction(
                    int(normalized[row, column].p),
                    int(normalized[row, column].q),
                )
                for row in range(normalized.rows)
            ],
            dtype=object,
        )
        real_matrix, imag_matrix = mu_exact(slice_basis @ direction, basis)
        normalized_real.append(real_matrix)
        normalized_imag.append(imag_matrix)
    normalized_dimension, _, normalized_minor = operator_coordinates(
        normalized_real, normalized_imag
    )
    if normalized_dimension != 3:
        raise RuntimeError("normalized fixed-weight directions are dependent")
    if weight_derivative * normalized != sy.zeros(4, 3):
        raise RuntimeError("Young weights are not exactly fixed")

    metadata = {
        "slice_parameter_dimension": slice_basis.shape[1],
        "operator_dimension": operator_dimension,
        "coefficient_gauge_dimension": (
            slice_basis.shape[1] - operator_dimension
        ),
        "young_derivative_rank": weight_derivative.rank(),
        "fixed_weight_parameter_nullity": len(nullspace),
        "fixed_weight_operator_dimension": fixed_dimension,
        "young_derivative": [
            [str(weight_derivative[row, column])
             for column in range(weight_derivative.cols)]
            for row in range(weight_derivative.rows)
        ],
        "operator_coordinate_minor": matrix_strings(operator_minor),
        "fixed_weight_coordinate_minor": matrix_strings(fixed_minor),
        "family_coordinate_minor": matrix_strings(normalized_minor),
        "coefficient_directions": [
            [str(normalized_coefficients[row, column])
             for row in range(normalized_coefficients.rows)]
            for column in range(normalized_coefficients.cols)
        ],
    }
    return fraction_array(normalized), metadata


def block_report(
    real_matrix: np.ndarray,
    imag_matrix: np.ndarray,
    cut: str,
    spaces: Sequence[Dict[str, object]],
) -> Dict[str, object]:
    def sparse_compression(
        matrix: np.ndarray, q_basis: np.ndarray
    ) -> np.ndarray:
        size = q_basis.shape[1]
        supports: List[List[Tuple[int, int]]] = []
        for column in range(size):
            supports.append(
                [
                    (row, int(q_basis[row, column]))
                    for row in range(q_basis.shape[0])
                    if q_basis[row, column]
                ]
            )
        compressed = np.empty((size, size), dtype=object)
        for row in range(size):
            for column in range(size):
                value = Fraction(0)
                for left_index, left_value in supports[row]:
                    for right_index, right_value in supports[column]:
                        value += (
                            left_value
                            * matrix[left_index, right_index]
                            * right_value
                        )
                compressed[row, column] = value
        return compressed

    blocks: List[Dict[str, object]] = []
    positive = True
    dimension_sum = 0
    for space in spaces:
        q_basis = space["q_basis"]
        # Clear denominators only after restriction.  Clearing an entire
        # 81-by-81 rational partial transpose at every cube vertex is much
        # slower and is unnecessary for the small-block proof.
        block_real_fraction = sparse_compression(real_matrix, q_basis)
        block_imag_fraction = sparse_compression(imag_matrix, q_basis)
        block_real, block_imag, denominator = to_int_pair(
            block_real_fraction, block_imag_fraction
        )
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
            raise RuntimeError(
                f"non-Hermitian compressed block for cut {cut!r}, "
                f"weight {space['weight']}: {block}"
            )
        lower, diagonal = hermitian_ldl(block)
        block_positive = all(value.is_positive is True for value in diagonal)
        positive = bool(positive and block_positive)
        dimension_sum += int(space["irrep_dimension"]) * size
        blocks.append(
            {
                "highest_weight": list(space["weight"]),
                "irrep_dimension": int(space["irrep_dimension"]),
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
                "positive": block_positive,
            }
        )

    expected_dimension = 54 if cut == "" else 81
    if dimension_sum != expected_dimension:
        raise RuntimeError(
            f"incomplete highest-weight decomposition for {cut!r}: "
            f"{dimension_sum} != {expected_dimension}"
        )
    return {
        "mixed_invariance_from_permutation_basis": True,
        "dimension_sum": dimension_sum,
        "positive": positive,
        "blocks": blocks,
    }


def range_highest_weight_spaces(pi_num: np.ndarray) -> List[Dict[str, object]]:
    """Highest-weight multiplicity bases for range(Pi), of total dimension 54."""
    spaces: List[Dict[str, object]] = []
    for full_space in highest_weight_spaces(""):
        projected = pi_num @ full_space["q_basis"]
        projected_sympy = sy.Matrix(
            [[int(value) for value in row] for row in projected]
        )
        columnspace = projected_sympy.columnspace()
        if not columnspace:
            continue
        integer_columns = [
            sy.Matrix(primitive_integer_vector(vector))
            for vector in columnspace
        ]
        basis = sy.Matrix.hstack(*integer_columns)
        if basis.cols > 1:
            basis = basis.T.lll().T
        q_basis = np.array(
            [
                [int(basis[row, column]) for column in range(basis.cols)]
                for row in range(basis.rows)
            ],
            dtype=object,
        )
        spaces.append(
            {
                "weight": full_space["weight"],
                "irrep_dimension": full_space["irrep_dimension"],
                "multiplicity": basis.cols,
                "q_basis": q_basis,
            }
        )
    total_dimension = sum(
        int(space["irrep_dimension"]) * int(space["multiplicity"])
        for space in spaces
    )
    if total_dimension != 54:
        raise RuntimeError(
            f"range highest-weight decomposition has dimension {total_dimension}"
        )
    return spaces


def exact_vertex_report(
    coefficients: np.ndarray,
    basis: Sequence[Dict[str, object]],
    cut_spaces: Dict[str, Sequence[Dict[str, object]]],
) -> Dict[str, object]:
    real_matrix, imag_matrix = mu_exact(coefficients, basis)
    report: Dict[str, object] = {
        "state": block_report(
            real_matrix, imag_matrix, "", cut_spaces["state"]
        ),
        "partial_transposes": {},
    }
    positive = bool(report["state"]["positive"])
    for cut, spaces in cut_spaces.items():
        if cut == "state":
            continue
        pt_real, pt_imag = pt_pair(real_matrix, imag_matrix, cut)
        pt_report = block_report(pt_real, pt_imag, cut, spaces)
        report["partial_transposes"][cut] = pt_report
        positive = bool(positive and pt_report["positive"])
    report["positive"] = positive
    report["young_weights"] = [str(value) for value in young_weights(real_matrix)]
    return report


def approximate_cube_start(
    base_coefficients: np.ndarray,
    coefficient_directions: Sequence[np.ndarray],
    basis: Sequence[Dict[str, object]],
    pi_num: np.ndarray,
    pivot_columns: Sequence[int],
    cuts: Sequence[str],
) -> int:
    """Find a conservative dyadic exponent using floating eigenvalues."""
    base_real, base_imag = mu_exact(base_coefficients, basis)
    direction_matrices = [
        mu_exact(direction, basis) for direction in coefficient_directions
    ]
    q_basis = np.array(pi_num[:, list(pivot_columns)], dtype=float)

    def complex_float(real_matrix: np.ndarray, imag_matrix: np.ndarray) -> np.ndarray:
        return np.array(real_matrix, dtype=float) + 1j * np.array(
            imag_matrix, dtype=float
        )

    base = complex_float(base_real, base_imag)
    directions = [
        complex_float(real_matrix, imag_matrix)
        for real_matrix, imag_matrix in direction_matrices
    ]
    for exponent in range(1, 50):
        epsilon = 2.0 ** (-exponent)
        valid = True
        for signs in itertools.product((-1, 1), repeat=3):
            matrix = base.copy()
            for sign, direction in zip(signs, directions):
                matrix = matrix + sign * epsilon * direction
            compressed = q_basis.T @ matrix @ q_basis
            if np.linalg.eigvalsh(compressed)[0] <= 1e-12:
                valid = False
                break
            for cut in cuts:
                pt = np.array(
                    pt_pair(matrix.real, matrix.imag, cut)[0], dtype=float
                ) + 1j * np.array(
                    pt_pair(matrix.real, matrix.imag, cut)[1], dtype=float
                )
                if np.linalg.eigvalsh(pt)[0] <= 1e-12:
                    valid = False
                    break
            if not valid:
                break
        if valid:
            return exponent
    raise RuntimeError("failed to find a numerical dyadic cube")


def main() -> None:
    certificate = json.loads(INPUT.read_text())
    cuts = tuple(certificate["cuts"])
    pi_num, pi_denominator = exact_pi(third_spec=certificate["third_spec"])
    basis = herm_basis_exact()
    base_coefficients, slice_basis = exact_slice(
        pi_num, pi_denominator, basis
    )
    print("exact affine slice reconstructed", flush=True)
    y_star = np.array(
        [Fraction(value) for value in certificate["slice_coordinates"]],
        dtype=object,
    )
    coefficients_star = base_coefficients + slice_basis @ y_star
    expected_coefficients = np.array(
        [Fraction(value) for value in certificate["c_r"]], dtype=object
    )
    if not np.all(coefficients_star == expected_coefficients):
        raise RuntimeError("base counterexample coefficients do not match")

    family_directions, dimension_report = fixed_weight_directions(
        slice_basis, basis
    )
    print("fixed-Young tangent directions constructed", flush=True)
    coefficient_directions = [
        slice_basis @ family_directions[:, column]
        for column in range(family_directions.shape[1])
    ]

    numerical_exponent = approximate_cube_start(
        coefficients_star,
        coefficient_directions,
        basis,
        pi_num,
        certificate["pivot_columns"],
        cuts,
    )
    print(
        f"floating preselection found dyadic exponent {numerical_exponent}",
        flush=True,
    )

    cut_spaces: Dict[str, Sequence[Dict[str, object]]] = {
        "state": range_highest_weight_spaces(pi_num)
    }
    for cut in cuts:
        cut_spaces[cut] = highest_weight_spaces(cut)
    print("highest-weight bases constructed", flush=True)

    # Verify the numerically suggested cube exactly.  If a leading pivot
    # vanishes at that scale, shrink dyadically until all vertices pass.
    exact_reports: Dict[str, object] = {}
    exponent = numerical_exponent
    while exponent < 60:
        epsilon = Fraction(1, 2**exponent)
        candidate_reports: Dict[str, object] = {}
        all_positive = True
        for signs in itertools.product((-1, 1), repeat=3):
            coefficients = coefficients_star.copy()
            for sign, direction in zip(signs, coefficient_directions):
                coefficients = coefficients + sign * epsilon * direction
            name = "".join("+" if sign > 0 else "-" for sign in signs)
            report = exact_vertex_report(
                coefficients, basis, cut_spaces
            )
            candidate_reports[name] = report
            all_positive = bool(all_positive and report["positive"])
            print(
                f"exact vertex {name} at 2^-{exponent}: "
                f"{report['positive']}",
                flush=True,
            )
        if all_positive:
            exact_reports = candidate_reports
            break
        exponent += 1
    else:
        raise RuntimeError("failed to certify a dyadic family cube")

    base_real, _ = mu_exact(coefficients_star, basis)
    weights_star = young_weights(base_real)
    weights_fixed = all(
        report["young_weights"] == [str(value) for value in weights_star]
        for report in exact_reports.values()
    )
    all_vertices_positive = all(
        report["positive"] for report in exact_reports.values()
    )
    if not weights_fixed or not all_vertices_positive:
        raise RuntimeError("family certificate checks failed")

    report = {
        "description": (
            "Three-dimensional fixed-Young-weight dyadic cube of exact "
            "full-PPT GME states around the compact counterexample"
        ),
        "source_certificate": INPUT.name,
        "third_spec": certificate["third_spec"],
        "pi_denominator": pi_denominator,
        "cuts": list(cuts),
        "dimensions": dimension_report,
        "base_slice_coordinates": [str(value) for value in y_star],
        "family_parameter_directions": [
            [
                str(family_directions[row, column])
                for row in range(family_directions.shape[0])
            ]
            for column in range(family_directions.shape[1])
        ],
        "young_weights": {
            label: str(value)
            for label, value in zip(YOUNG_LABELS, weights_star)
        },
        "cube": {
            "definition": (
                "y = y_* + epsilon * sum_r t_r d_r, "
                "-1 <= t_r <= 1"
            ),
            "dimension": 3,
            "epsilon": str(Fraction(1, 2**exponent)),
            "dyadic_exponent": exponent,
            "normalization": "max_k |(S d_r)_k| = 1 for each r",
            "vertex_count": len(exact_reports),
        },
        "vertices": exact_reports,
        "checks": {
            "operator_slice_dimension": dimension_report["operator_dimension"]
            == 6,
            "fixed_weight_operator_dimension": (
                dimension_report["fixed_weight_operator_dimension"] == 3
            ),
            "all_vertices_exactly_positive": all_vertices_positive,
            "all_vertices_have_identical_young_weights": weights_fixed,
            "whole_cube_positive_by_convexity": True,
            "whole_cube_gme_by_range_obstruction": bool(weights_star[-1] > 0),
        },
    }
    OUTPUT.write_text(json.dumps(report, indent=2) + "\n")
    print(
        "AFFINE OPERATOR DIMENSION:",
        dimension_report["operator_dimension"],
    )
    print(
        "FIXED-YOUNG OPERATOR DIMENSION:",
        dimension_report["fixed_weight_operator_dimension"],
    )
    print("YOUNG WEIGHTS:", report["young_weights"])
    print(
        "EXACT DYADIC CUBE:",
        f"dimension 3, epsilon={report['cube']['epsilon']}",
    )
    print("ALL 8 VERTICES STATE-PD AND FULL-PT-PD:", all_vertices_positive)
    print("FIXED-YOUNG FULL-PPT GME FAMILY VALID ->", OUTPUT)


if __name__ == "__main__":
    main()
