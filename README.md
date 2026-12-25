# PPT_Simplex

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.18005753.svg)](https://doi.org/10.5281/zenodo.18005753)
[![verify](https://github.com/afwada555-web/PPT_Simplex/actions/workflows/verify.yml/badge.svg)](https://github.com/afwada555-web/PPT_Simplex/actions/workflows/verify.yml)

四つの qutrit の Young 対角状態：全状態の biseparability と PPT 領域の多面体表示

和田一紘（Kazuhiro Wada）、2026 年 12 月 25 日

論文の PDF、TeX ソース、Lean 4 の形式化、検証プログラム、過去の公開版の正誤表をまとめたリポジトリです。
An English summary is at the end of this file.

| 読みたいもの | ファイル |
|---|---|
| 本文 | [PDF](pdf/main.pdf) / [TeX](main.tex) |
| 拡張稿 | [PDF](pdf/main_ext.pdf) / [TeX](main_ext.tex) |
| 補足資料 | [PDF](pdf/supplementary.pdf) / [TeX](supplementary.tex) |
| **正誤表**（過去の版の訂正 20 件） | [PDF](pdf/errata_zenodo.pdf) / [TeX](errata/errata_zenodo.tex) |
| Lean 4 の形式化 | [lean_ppt/](lean_ppt/) |
| 検証プログラム | [tools/numerics/](tools/numerics/)、[run_checks.sh](run_checks.sh) |
| 一括ダウンロード（PDF、TeX、Lean、検証プログラム、正誤表） | [zip（2.4 MB）](https://github.com/afwada555-web/PPT_Simplex/raw/main/release/young-diagonal-four-qutrit-2026-12-25.zip) |

> **過去の版を読んだ方へ**：このリポジトリの `4-qutrit_PPT_Note_2025.pdf` にも訂正があります（正誤表の B9 と B10）。

## 何が書いてあるか

| PDF | 内容 | TeX |
|---|---|---|
| `pdf/main.pdf` | **本文**。Young 対角状態はすべて biseparable であること、全二分割で PPT となる重みの多面体、一般の n, d への拡張 | `main.tex` |
| `pdf/main_ext.pdf` | **拡張稿**。粒子の入れ替えの対称性を外すと、全二分割で PPT でありながら biseparable でない状態があること | `main_ext.tex` |
| `pdf/supplementary.pdf` | **補足資料**。問題設定と用語の解説 | `supplementary.tex` |
| `pdf/errata_zenodo.pdf` | **正誤表**。このレコードの過去の版と「Survey of PPT」の誤りと訂正 | `errata/errata_zenodo.tex` |

はじめての方は、補足資料、本文の順に読むと入りやすいです。

## 主張と確認方法

| 主張 | 紙の証明 | Lean 4 | プログラム |
|---|---|---|---|
| 任意の Young 対角状態は biseparable | 本文 | あり `young_simplex_bisep` | `verify_finite_product_decomposition.py` |
| PPT 多面体は六点の凸包 | 本文 | あり `pppt_convex_vertices` | `verify_pt_spectrum.py` |
| 不等式と、部分転置の半正定値性の同値 | 本文 | なし | `verify_pt_spectrum.py` |
| 完全分離可能なら Tr(Sρ) ≥ 2/3 | 本文 | なし（仮定として使用） | `verify_errata.py`（数値） |
| 一般の n, d の結果 | 本文 | なし | `verify_column_criterion.py`, `verify_cutwise_ppt.py` |
| 拡張稿の反例 | 拡張稿（有理数の計算を含む） | なし | `verify_sigma_compact_counterexample.py`, `sigma_E1_*.py` ほか |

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

同じ状態族は Rico, Grinko, Krebs, Zaw（arXiv:2511.13822, Phys. Rev. Lett. 137, 100203 (2026)）が扱っています。本文 1.2 節に差分を書きました。

## 過去の版との関係

この版は、過去の版の本文を置き換えます。訂正箇所は `pdf/errata_zenodo.pdf` にまとめました。

## AI の利用

文献調査、文書作成、プログラムと Lean コードの作成に AI（Claude）を用いました。内容の責任は著者が負います。

## ライセンス

文書（PDF と TeX）は CC BY 4.0、プログラム（`tools/`, `lean_ppt/`, `run_checks.sh`）は MIT License です。`LICENSE.md` を参照してください。

## English summary

This package contains the paper (in Japanese) with its TeX sources, a Lean 4 formalization, verification programs and errata for the earlier versions of this record.

We study four-qutrit states that commute with all permutations of the particles and are invariant under U⊗U⊗U⊗U. Such a state is fixed by four Young weights.

1. Every such state is biseparable. The proof writes the four extreme points as mixtures of product states and does not use the partial transpose. The operator-level statement is formalized in Lean 4 (`young_simplex_bisep`).
2. The weights that are PPT across all seven bipartitions form a polytope with six rational vertices and five facets. The spectrum of the partial transpose is given with multiplicities. The equivalence between the inequalities and positivity of the partial transpose is proved in the paper and is not formalized.
3. The extended manuscript (`main_ext`) drops the permutation symmetry and gives, with rational data, states that are PPT across all bipartitions and not biseparable.

The same family of states was studied by Rico, Grinko, Krebs and Zaw (arXiv:2511.13822); Section 1.2 of the paper states the differences.
