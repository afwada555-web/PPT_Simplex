# PPT_Simplex

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.18005753.svg)](https://doi.org/10.5281/zenodo.18005753)
[![verify](https://github.com/afwada555-web/PPT_Simplex/actions/workflows/verify.yml/badge.svg)](https://github.com/afwada555-web/PPT_Simplex/actions/workflows/verify.yml)

四つの qutrit の Young 対角状態：全状態の biseparability と PPT 領域の多面体表示

和田一紘（Kazuhiro Wada）、2026 年 12 月 26 日

論文の PDF、TeX ソース、Lean 4 の形式化、検証プログラム、過去の公開版の正誤表をまとめたリポジトリです。
An English summary is at the end of this file.

| 読みたいもの | ファイル |
|---|---|
| 本文 | [PDF](pdf/main.pdf) / [TeX](main.tex) |
| 拡張稿 | [PDF](pdf/main_ext.pdf) / [TeX](main_ext.tex) |
| 補足資料 | [PDF](pdf/supplementary.pdf) / [TeX](supplementary.tex) |
| **正誤表**（過去の版の訂正 25 件） | [PDF](pdf/errata_zenodo.pdf) / [TeX](errata/errata_zenodo.tex) |
| Lean 4 の形式化 | [lean_ppt/](lean_ppt/) |
| 検証プログラム | [tools/numerics/](tools/numerics/)、[run_checks.sh](run_checks.sh) |
| 一括ダウンロード（PDF、TeX、Lean、検証プログラム、正誤表） | [zip（3.0 MB）](https://github.com/afwada555-web/PPT_Simplex/raw/main/release/young-diagonal-four-qutrit-2026-12-26-r2.zip) |

> **過去の版を読んだ方へ**：このリポジトリの `4-qutrit_PPT_Note_2025.pdf` にも訂正があります（正誤表の B9 と B10）。

## 何が書いてあるか

| PDF | 内容 | TeX |
|---|---|---|
| `pdf/main.pdf` | **本文**。Young 対角状態はすべて biseparable であること、全二分割で PPT となる重みの多面体、一般の n, d への拡張、重複度のある場合の分類、複数個の状態、六つの qutrit | `main.tex` |
| `pdf/main_ext.pdf` | **拡張稿**。粒子の入れ替えの対称性を外すと、全二分割で PPT でありながら biseparable でない状態があること。同じ重みをもつ二つの球と、三つの qutrit の線分 | `main_ext.tex` |
| `pdf/supplementary.pdf` | **補足資料**。はじめて読む人のための案内。二粒子の Werner 状態と isotropic 状態から始める | `supplementary.tex` |
| `pdf/errata_zenodo.pdf` | **正誤表**。このレコードの過去の版と「Survey of PPT」の誤りと訂正 | `errata/errata_zenodo.tex` |

はじめての方は、補足資料、本文の順に読むと入りやすいです。

## 主張と確認方法

| 主張 | 紙の証明 | Lean 4 | プログラム |
|---|---|---|---|
| 任意の Young 対角状態は biseparable | 本文 | あり `young_simplex_bisep` | `verify_finite_product_decomposition.py` |
| PPT 多面体は六点の凸包 | 本文 | 凸包に含まれること（`pppt_convex_vertices`）と、六点が不等式を満たすこと | `verify_pt_spectrum.py` |
| 不等式と、部分転置の半正定値性の同値 | 本文 | なし | `verify_pt_spectrum.py` |
| 完全分離可能なら Tr(Sρ) ≥ 2/3 | 本文 | なし（仮定として使用） | `verify_errata.py`（数値） |
| 一般の n, d の結果 | 本文 | なし | `verify_column_criterion.py`, `verify_cutwise_ppt.py` |
| 二粒子に縮めると Werner 状態、その部分転置は isotropic 状態の形 | 本文 | なし | `verify_two_particle_reduction.py` |
| 拡張稿の反例 | 拡張稿（有理数の計算を含む） | なし | `verify_e1_by_hand.py`, `verify_sigma_compact_counterexample.py`, `sigma_E1_*.py` ほか |
| 四体の完全分離領域と全次元の PPT 領域 | 本文。完全分離は Barrett–Hall–Loewy の定理の適用 | なし | `verify_young_fs.py`, `verify_young_dimension.py` |
| 混合重みの分離型と重複度 | 本文 | なし | `verify_young_types.py`, `verify_young_type211.py`, `verify_young_multiplicity.py`, `verify_multiplicity_construction.py` |
| 複数コピーでの GME の領域、境界で必要な個数が発散すること、端点に必要な個数 | 本文、有理数の証明書 | なし | `verify_activation.py`, `verify_copy_number.py` |
| 六つの qutrit での全 PPT 領域の非多面体性 | 本文と整数証明書 | なし | `verify_six_ppt.py`, `verify_six_crosscheck.py` |
| 同じ四重みの二つの19次元球、任意の混合雑音 | 拡張稿と有理数の計算 | なし | `verify_quadratic_gme.py` |
| 三つの qutrit で重みを固定した線分の境目 5/6 | 拡張稿と記号計算 | なし | `verify_three_qutrits.py` |

## フォルダ

```
pdf/              読むための PDF
main.tex, main_ext.tex, supplementary.tex, errata/, sections/, preamble/   TeX ソース
lean_ppt/         Lean 4 の形式化（Lean 4.9.1, Mathlib v4.9.1）
tools/            検証プログラムと、反例の有理数データ（JSON）
run_checks.sh     検証プログラムの一括実行
src/, scripts/, tests/, verify_one_shot_ONEFILE_refactored.py, 4-qutrit_PPT_Note_2025.pdf
                  2025 年 12 月の最初の公開版と、その検証コード（下記）
```

## 自分で確かめる

検証プログラム（Python 3.11 以上。4 コアで 5 分ほど）：

```bash
python3 -m pip install -r requirements.txt
```

```bash
bash run_checks.sh
```

PDF の作り直し（TeX Live の LuaLaTeX と日本語フォント）：

```bash
latexmk -lualatex main.tex main_ext.tex supplementary.tex
```

```bash
cd errata && latexmk -lualatex errata_zenodo.tex
```

Lean（[elan](https://github.com/leanprover/elan) が必要です。Lean 4.9.1 は `lean_ppt/lean-toolchain` に従って自動で入り、初回は Mathlib のキャッシュをダウンロードします）：

```bash
git clone https://github.com/afwada555-web/PPT_Simplex.git
```

```bash
cd PPT_Simplex/lean_ppt && lake exe cache get && lake build
```

終わりに `Build completed successfully.` と出て、途中に次の行があれば、証明はすべて検査に通っています。

```text
axiom audit: 1474 declarations, axioms [propext, Quot.sound, Classical.choice]
'Ppt.young_simplex_bisep' depends on axioms: [propext, Classical.choice, Quot.sound]
```

主定理は [`young_simplex_bisep`](lean_ppt/Ppt/QI4QutritYoungBisep.lean) です。GitHub 上でも、変更のたびに [Actions](https://github.com/afwada555-web/PPT_Simplex/actions/workflows/verify.yml) が Lean と検証プログラムを実行します。

`Ppt/AxiomAudit.lean` が、`sorry` や `propext`, `Classical.choice`, `Quot.sound` 以外の公理が使われていればビルドを失敗させます。

## 2025 年の検証コード

最初の公開版（`4-qutrit_PPT_Note_2025.pdf`）に付けたコードも残してあります。使い方は [README_v01.md](README_v01.md) にあります。

```bash
python3 -m pip install sympy pytest
```

```bash
PYTHONPATH=src python3 -m pytest tests -q
```

このコードと README_v01.md は、交差分割 13|24 の条件を 2×2 ブロックの行列式で説明しています。結論（13|24 は新しい条件を生まない）は正しく、理由の説明は現行の本文で改めました。13|24 と 12|34 の部分転置は粒子 2 と 3 の入れ替えで移り合い、固有値が重複度まで一致します。詳しくは正誤表の B9 を見てください。

## 先行研究

同じ状態族は Rico, Grinko, Krebs, Zaw（arXiv:2511.13822, Phys. Rev. Lett. 137, 100203 (2026)）が扱っています。本文の「先行研究との関係」の節に差分を書きました。

## 過去の版との関係

この版は、過去の版の本文を置き換えます。訂正箇所は `pdf/errata_zenodo.pdf` にまとめました。

## AI の利用

文献調査、文書作成、プログラムと Lean コードの作成に AI（Claude）を用いました。2026 年 12 月 26 日の追加分には ChatGPT（Codex）を用い、文献の照合、数式の導出、原稿および再検証コードの作成を行いました。人間の第三者による査読を示すものではありません。内容の責任は著者が負います。

## ライセンス

文書（PDF と TeX）は CC BY 4.0、プログラム（`tools/`, `lean_ppt/`, `run_checks.sh`）は MIT License です。`LICENSE.md` を参照してください。

## English summary

This package contains the paper (in Japanese) with its TeX sources, a Lean 4 formalization, verification programs and errata for the earlier versions of this record.

We study four-qutrit states that commute with all permutations of the particles and are invariant under U⊗U⊗U⊗U. Such a state is fixed by four Young weights.

1. Every such state is biseparable. The proof writes the four extreme points as mixtures of product states and does not use the partial transpose. The operator-level statement is formalized in Lean 4 (`young_simplex_bisep`).
2. The weights that are PPT across all seven bipartitions form a polytope with six rational vertices and five facets. The spectrum of the partial transpose is given with multiplicities. The equivalence between the inequalities and positivity of the partial transpose is proved in the paper and is not formalized.
3. The extended manuscript (`main_ext`) drops the permutation symmetry and gives, with rational data, states that are PPT across all bipartitions and not biseparable.

4. The updated manuscripts derive the four-party fully separable region from the Barrett–Hall–Loewy theorem, treat mixed partition types and give an integer-assisted proof of a curved fully PPT boundary for six qutrits.
5. Two balls in the same 19-dimensional fixed-weight space certify coexistence of fully separable and fully PPT genuinely multipartite entangled states. The radius estimates are lower bounds.
6. For one particle against a block of a single Young type with multiplicity m, PPT equals separability for all U(d)-invariant states if and only if m = 1 or the Young diagram has at most one strict row drop. Counterexamples in the other cases are built from two measurements that cannot be performed jointly. For a four-qutrit example, the thresholds for two kinds of noise are computed.
7. On a segment of three-qutrit states with fixed Young weights, all states are PPT across every bipartition and the state is genuinely multipartite entangled if and only if p > 5/6. The entanglement witness used there is of a known form (Denker, Imai, Gühne, arXiv:2506.15609).

Items 4 to 7 are proved in the paper, with computer checks, and are not covered by the Lean files in this package.

The same family of states was studied by Rico, Grinko, Krebs and Zaw (arXiv:2511.13822); the section on related work (先行研究との関係) states the differences.
