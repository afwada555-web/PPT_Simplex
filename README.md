# Young-Simplex

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.18005754.svg)](https://doi.org/10.5281/zenodo.18005754)

4-qutrit PPT (Positive Partial Transpose) 検証用のスクリプト群です。
解析・検証用に最小限のソースコードで構成されており、有理数演算のみを用いた厳密な検証と、ログ・テストによる再現性を確保しています。

## 📁 フォルダ構成（Young-Simplex）

```text
Young-Simplex/
├─ src/             # 解析・検証用のコア実装
├─ scripts/         # CLI エントリーポイントおよび補助スクリプト
├─ tests/           # SymPy ベースの回帰テスト
└─ logs/verify/     # 検証ログの出力先（実行時に生成）
```

## 📦 依存関係 (Dependencies)

実行には以下のパッケージが必要です。

```bash
pip install sympy youngsym
```
* **sympy**: 記号計算・有理数演算に使用
* **youngsym**: 表現論関連の計算に使用

## 🚀 使い方 (Usage)

プロジェクトルートに移動し、`src` ディレクトリにパスを通した状態で実行してください。

### 1. 厳密な検証の実行 (Verify All)
すべてのカット (`12|34`, `1|234`, `13|24`) に対して記号演算による検証を行い、ログを保存します。

```bash
PYTHONPATH=src python -m young_simplex.cli.verify_all --cuts 12|34 1|234 13|24 --log-level DEBUG
```
* **出力**: `logs/verify/verify_all_*.log`
* **オプション**:
  * `--fail-fast`: 最初の失敗で即時停止
  * `--format json`: 結果をJSON形式で出力

### 2. 改ざん検知・自己反証 (Self-Check)
再構成チェックに「自己反証」モードを加え、改ざん時に必ず `diff != 0` になることを確認します。特に `13|24` では、構造的 2×2 ブロックの改ざん検知も含みます。

```bash
PYTHONPATH=src python -m young_simplex.cli.verify_all --self-check
```

### 3. PPT不等式の突き合わせ
ブロックから導かれる PPT 不等式を、論文 (`4-qutrit_PPT_Note_2025.pdf`) の式と突き合わせます。

```bash
PYTHONPATH=src python -m young_simplex.cli.verify_all --ineqs
```

## 🧪 テスト (Tests)

SymPy ベースの回帰テストを実行します。

```bash
python -m pytest
# または
pytest -q
```

---

## 📝 Technical Note: Verification for the crossed cut (13|24)

For the crossed bipartition **13|24**, the verification step is designed specifically to reproduce the analytic PPT inequality reported in the paper.

### Role of 2×2 blocks
Partial transposes for the crossed bipartition 13|24 decompose into structural 2×2 blocks. These blocks represent equivalent invariant subspaces but may differ by basis permutations or sign conventions.

### Determinant-only verification
The verification compares these blocks via spectral data rather than demanding literal entrywise identity.

1.  **Eigenvalues & Determinants**: For any 2×2 block $B$, the eigenvalues are determined by $\operatorname{tr}(B)$ and $\det(B)$.
2.  **Sufficiency**: Since the 1×1 slices enforce nonnegativity of the diagonal entries, the PPT feasibility depends only on the determinant.
3.  **Result**: Verifying that every structural 2×2 block has the same determinant is sufficient to recover the paper’s condition (e.g., $w_4 \cdot w_{31} \ge 0$).

### What is intentionally not checked
* Entrywise equality of the 2×2 blocks (basis-dependent).
* Equality of trace.

### Exactness
All computations in this verification pipeline are **symbolic**—no floating-point arithmetic or numerical approximation is used. The equality checks are exact.

## ⚠️ メモ
* **ログ**: 実行時に生成されるログファイルはリポジトリに含まれていません。必要に応じて `logs/verify/` が自動生成されます。
* **環境変数**: 外部モジュール読み込みのため、常に `PYTHONPATH=src` (または適切な環境変数設定) を確認してください。
