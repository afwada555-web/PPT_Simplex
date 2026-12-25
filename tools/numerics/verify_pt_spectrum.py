"""部分転置の固有値表（main.tex の表 tab:pt-spectrum）と PPT 多面体の頂点を有理数で確かめる。

(1) 81 次元の整数行列 24*P_lambda を作り、12|34 と 1|234 で部分転置する。
(2) 表の固有値 e_j(w) について prod_j (rho^{T_X} - e_j) = 0 を、w の一次独立な点と
    乱数の有理点で確かめ、重複度を冪和 Tr (rho^{T_X})^k (k=0..m-1) から一意に決める。
(3) 三つ組 10 通りの連立方程式を解き、頂点が V1..V6 であることを確かめる。
(4) 残りの不等式を五本の正係数の和に書く恒等式を確かめる。
(5) 七つの二分割の特性量（冪和）が代表と一致することを確かめる。

行列計算は Python の整数だけを使う（numpy の object 型）。使い方: python3 tools/numerics/verify_pt_spectrum.py
"""
from __future__ import annotations

import itertools
import random
import sys
from fractions import Fraction as F
from math import lcm

import numpy as np

D, N = 3, 4
LAMS = ["4", "31", "22", "211"]
RANK = {"4": 15, "31": 45, "22": 12, "211": 9}
DIMS = {"4": 1, "31": 3, "22": 2, "211": 3}
CHI = {  # 循環型 -> 指標
    (1, 1, 1, 1): dict(zip(LAMS, (1, 3, 2, 3))),
    (2, 1, 1): dict(zip(LAMS, (1, 1, 0, -1))),
    (2, 2): dict(zip(LAMS, (1, -1, 2, -1))),
    (3, 1): dict(zip(LAMS, (1, 0, -1, 0))),
    (4,): dict(zip(LAMS, (1, -1, 0, 1))),
}

# w211 を消去しない形の一次式（係数は w4, w31, w22, w211 の順）
FORMS = {
    "f1": (24, 4, -15, 0), "f2": (6, -2, 3, 0), "f3": (2, 2, 5, 0), "f4": (0, 0, 3, -2),
    "f5": (0, 1, 0, -1), "f6": (0, 0, 3, 4), "f7": (0, 1, 0, 5),
    "g1": (9, -1, 0, 0), "g2": (1, 1, 0, 0), "g3": (0, F(1, 6), F(3, 4), F(-1, 2)),
    "g4": (0, 6, -9, -2), "g5": (0, 0, 0, 1), "g6": (0, 2, 5, 10),
}
# 論文の式（w211 = 1 - w4 - w31 - w22 を代入した形; 定数, w4, w31, w22）
PAPER = {
    "f1": (0, 24, 4, -15), "f2": (0, 6, -2, 3), "f3": (0, 2, 2, 5), "f4": (-2, 2, 2, 5),
    "f5": (-1, 1, 2, 1), "f6": (4, -4, -4, -1), "f7": (5, -5, -4, -5),
    "g1": (0, 9, -1, 0), "g2": (0, 1, 1, 0), "g3": (F(-1, 2), F(1, 2), F(2, 3), F(5, 4)),
    "g4": (-2, 2, 8, -7), "g5": (1, -1, -1, -1), "g6": (10, -10, -8, -5),
}
TABLE = {  # 固有値 = 一次式 / 分母, 重複度
    (0, 1): {"f1": (360, 8), "f2": (36, 1), "f3": (180, 27), "f4": (18, 1),
             "f5": (36, 16), "f6": (72, 8), "f7": (90, 20)},
    (0,): {"g1": (90, 6), "g2": (60, 24), "g3": (12, 12), "g4": (144, 6),
           "g5": (9, 3), "g6": (240, 30)},
}
V = {
    "V1": (F(1, 20), F(9, 20), F(1, 5), F(3, 10)),
    "V2": (F(7, 115), F(48, 115), F(24, 115), F(36, 115)),
    "V3": (F(1, 14), F(9, 14), F(2, 7), F(0)),
    "V4": (F(3, 23), F(12, 23), F(8, 23), F(0)),
    "V5": (F(1, 4), F(3, 4), F(0), F(0)),
    "V6": (F(1), F(0), F(0), F(0)),
}
FACETS = ["f1", "f2", "f4", "g4", "g5"]
COMBOS = {  # 五本の正係数の和
    "w4": {"f2": F(1, 6), "g4": F(1, 18), "g5": F(1, 9)},
    "w31": {"f4": F(1, 2), "g4": F(1, 6), "g5": F(4, 3)},
    "w22": {"f4": F(1, 3), "g5": F(2, 3)},
    "f5": {"f4": F(1, 2), "g4": F(1, 6), "g5": F(1, 3)},
    "g1": {"f1": F(1, 6), "f2": F(5, 6)},
    "g3": {"f4": F(1, 3), "g4": F(1, 36), "g5": F(2, 9)},
}


def cycle_type(p):
    seen, out = set(), []
    for i in range(N):
        k, j = 0, i
        while j not in seen:
            seen.add(j)
            j = p[j]
            k += 1
        if k:
            out.append(k)
    return tuple(sorted(out, reverse=True))


def projectors24():
    """24 * P_lambda を整数行列で返す。"""
    idx = list(itertools.product(range(D), repeat=N))
    pos = {v: i for i, v in enumerate(idx)}
    out = {lam: np.zeros((D**N, D**N), dtype=np.int64) for lam in LAMS}
    for p in itertools.permutations(range(N)):
        ct = cycle_type(p)
        for col, v in enumerate(idx):
            u = [0] * N
            for k in range(N):
                u[p[k]] = v[k]
            row = pos[tuple(u)]
            for lam in LAMS:
                out[lam][row, col] += DIMS[lam] * CHI[ct][lam]
    return out


def partial_transpose(a, X):
    t = a.reshape((D,) * (2 * N))
    axes = list(range(2 * N))
    for k in X:
        axes[k], axes[N + k] = axes[N + k], axes[k]
    return t.transpose(axes).reshape(D**N, D**N)


def dot(c, w):
    return sum((F(a) * b for a, b in zip(c, w)), F(0))


def int_matrix(w, pts):
    """rho(w)^{T_X} を (整数行列, 共通分母) で返す。"""
    co = [w[i] / (24 * RANK[lam]) for i, lam in enumerate(LAMS)]
    den = 1
    for c in co:
        den = lcm(den, c.denominator)
    m = sum(int(c * den) * pts[lam].astype(object) for c, lam in zip(co, LAMS))
    return m, den


def power_sums(m, den, kmax):
    out, cur = [], np.eye(D**N, dtype=object) * 1
    for k in range(kmax + 1):
        out.append(F(int(np.trace(cur)), den**k))
        cur = cur.dot(m)
    return out


def solve(rows, rhs):
    a = [[F(x) for x in r] + [F(b)] for r, b in zip(rows, rhs)]
    n = len(a)
    for i in range(n):
        p = next((r for r in range(i, n) if a[r][i] != 0), None)
        if p is None:
            return None
        a[i], a[p] = a[p], a[i]
        a[i] = [x / a[i][i] for x in a[i]]
        for r in range(n):
            if r != i and a[r][i] != 0:
                a[r] = [x - a[r][i] * y for x, y in zip(a[r], a[i])]
    return [r[-1] for r in a]


def main() -> int:
    ok = True

    def check(name, cond):
        nonlocal ok
        ok &= bool(cond)
        print(("PASS " if cond else "FAIL ") + name)

    P = projectors24()
    check("Tr P_lambda = 15, 45, 12, 9", all(np.trace(P[l]) == 24 * RANK[l] for l in LAMS))

    # 一次式の書き換え
    good = True
    for k, (c0, c4, c31, c22) in PAPER.items():
        a4, a31, a22, a211 = map(F, FORMS[k])
        good &= (a211, a4 - a211, a31 - a211, a22 - a211) == (c0, c4, c31, c22)
    check("w211 を代入した形が論文の f_i, g_j と一致", good)

    rng = random.Random(1)
    pts_w = [tuple(F(int(i == j)) for j in range(4)) for i in range(4)]
    raw = [rng.randint(1, 50) for _ in range(4)]
    pts_w.append(tuple(F(r, sum(raw)) for r in raw))  # 固有値がすべて異なる一般の点

    for X, tab in TABLE.items():
        name = "12|34" if X == (0, 1) else "1|234"
        PT = {l: partial_transpose(P[l], X) for l in LAMS}
        com = all((PT[a].dot(PT[b]) == PT[b].dot(PT[a])).all() for a in LAMS for b in LAMS)
        check(f"{name}: 部分転置した射影子どうしは可換", com)
        for w in pts_w:
            m, den = int_matrix(w, PT)
            eig = {k: dot(FORMS[k], w) / q for k, (q, _) in tab.items()}
            vals = sorted(set(eig.values()))
            prod = np.eye(D**N, dtype=object) * 1
            for e in vals:
                g = m * e.denominator - np.eye(D**N, dtype=object) * int(e.numerator * den)
                prod = prod.dot(g)
            zero = not prod.any()
            ps = power_sums(m, den, len(vals) - 1)
            mult = solve([[v**k for v in vals] for k in range(len(vals))], ps)
            want = [sum(q for kk, (_, q) in tab.items() if eig[kk] == v) for v in vals]
            check(f"{name}: w={tuple(map(str, w))} の固有値と重複度", zero and mult == want)

    w = pts_w[-1]
    ref = {}
    for r in (1, 2):
        for X in itertools.combinations(range(N), r):
            m, den = int_matrix(w, {l: partial_transpose(P[l], X) for l in LAMS})
            ref.setdefault(r, []).append(power_sums(m, den, 7))
    check("置換で移り合う二分割は同じスペクトル（冪和 k<=7）",
          all(all(p == v[0] for p in v) for v in ref.values()))

    unit = {"w4": (1, 0, 0, 0), "w31": (0, 1, 0, 0), "w22": (0, 0, 1, 0)}
    good = True
    for k, combo in COMBOS.items():
        lhs = tuple(map(F, FORMS.get(k, unit.get(k))))
        rhs = tuple(sum((c * F(FORMS[b][i]) for b, c in combo.items()), F(0)) for i in range(4))
        good &= lhs == rhs
    check("残りの不等式は五本の正係数の和", good)

    feasible = set()
    for tri in itertools.combinations(FACETS, 3):
        s = solve([FORMS[t] for t in tri] + [(1, 1, 1, 1)], [0, 0, 0, 1])
        if s is not None and all(dot(FORMS[b], s) >= 0 for b in FACETS):
            feasible.add(tuple(s))
    check("頂点は V1..V6 の六つ", feasible == set(V.values()))
    for b in FACETS:
        tight = [k for k, v in V.items() if dot(FORMS[b], v) == 0]
        check(f"{b}=0 の面は頂点 {tight} を含む", len(tight) >= 3)
    print("OVERALL", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
