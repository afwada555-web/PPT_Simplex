"""Minimal linear algebra helpers to avoid external dependencies."""
from __future__ import annotations

import math
import random
from typing import Iterable, List, Sequence, Tuple


Matrix = List[List[complex]]
Vector = List[complex]


def zeros(rows: int, cols: int) -> Matrix:
    return [[0.0j for _ in range(cols)] for _ in range(rows)]


def eye(n: int) -> Matrix:
    m = zeros(n, n)
    for i in range(n):
        m[i][i] = 1.0
    return m


def mat_add(a: Matrix, b: Matrix) -> Matrix:
    rows = len(a)
    cols = len(a[0])
    return [[a[r][c] + b[r][c] for c in range(cols)] for r in range(rows)]


def mat_scalar_mul(a: Matrix, scalar: complex) -> Matrix:
    return [[scalar * a[r][c] for c in range(len(a[0]))] for r in range(len(a))]


def matmul(a: Matrix, b: Matrix) -> Matrix:
    rows, cols, inner = len(a), len(b[0]), len(b)
    result = zeros(rows, cols)
    for i in range(rows):
        for k in range(inner):
            aik = a[i][k]
            if aik == 0:
                continue
            for j in range(cols):
                result[i][j] += aik * b[k][j]
    return result


def dagger(a: Matrix) -> Matrix:
    rows, cols = len(a), len(a[0])
    result = zeros(cols, rows)
    for i in range(rows):
        for j in range(cols):
            result[j][i] = a[i][j].conjugate()
    return result


def trace(a: Matrix) -> complex:
    return sum(a[i][i] for i in range(len(a)))


def outer(vec: Vector, vec_conj: Vector) -> Matrix:
    return [[vec[i] * vec_conj[j].conjugate() for j in range(len(vec_conj))] for i in range(len(vec))]


def vec_norm(vec: Vector) -> float:
    return math.sqrt(sum((v.real * v.real + v.imag * v.imag) for v in vec))


def normalize(vec: Vector) -> Vector:
    nrm = vec_norm(vec)
    if nrm == 0:
        raise ValueError("Cannot normalize zero vector")
    return [v / nrm for v in vec]


def kron_vectors(v1: Vector, v2: Vector) -> Vector:
    return [a * b for a in v1 for b in v2]


def reshape_three(vec: Vector, d: int) -> List[List[List[complex]]]:
    cube = [[[0.0j for _ in range(d)] for _ in range(d)] for _ in range(d)]
    for i in range(d):
        for j in range(d):
            for k in range(d):
                idx = i * d * d + j * d + k
                cube[i][j][k] = vec[idx]
    return cube


def flatten_three(cube: List[List[List[complex]]], d: int) -> Vector:
    vec: Vector = []
    for i in range(d):
        for j in range(d):
            for k in range(d):
                vec.append(cube[i][j][k])
    return vec


def random_complex_vector(dim: int) -> Vector:
    return [random.gauss(0, 1) + 1j * random.gauss(0, 1) for _ in range(dim)]


def real_if_close(value: complex, tol: float = 1e-10) -> float:
    if abs(value.imag) < tol:
        return value.real
    return value.real


def allclose(a: Matrix, b: Matrix, tol: float = 1e-8) -> bool:
    rows, cols = len(a), len(a[0])
    for i in range(rows):
        for j in range(cols):
            if abs(a[i][j] - b[i][j]) > tol:
                return False
    return True



def mat_sum(mats: Iterable[Matrix]) -> Matrix:
    mats = list(mats)
    if not mats:
        return []
    rows, cols = len(mats[0]), len(mats[0][0])
    result = zeros(rows, cols)
    for m in mats:
        for i in range(rows):
            for j in range(cols):
                result[i][j] += m[i][j]
    return result


def scalar_trace_product(a: Matrix, b: Matrix) -> complex:
    prod = matmul(a, b)
    return trace(prod)

