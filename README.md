https://zenodo.org/records/18005754

フォルダ　Young-Simplex　は中身が一緒のファイルが入ってるので無視してください！

# Young-Simplex

4-qutrit PPT 検証用のスクリプト群を、読みやすいフォルダ構成に整理しました。ソースは解析向けに最小限へまとめてあり、ログとテストで再現性を確保します。

## フォルダ構成
```
Young-Simplex/
├─ src/                          # 解析・検証用の実装
├─ scripts/                     # CLI エントリーポイント
├─ tests/                       # SymPy ベースの回帰テスト
└─ logs/verify/                 # 検証ログの出力先
```

## 使い方
- 厳密な検証を実行してログを残す:
  1. 依存パッケージをインストールした仮想環境で、ルートに移動します。
  2. `PYTHONPATH=src` を付けて CLI を起動すると、すべてのカットに対して有理数演算のみで検証が走り、`logs/verify/` に完全なログが保存されます。

  ```bash
  PYTHONPATH=src python -m young_simplex.cli.verify_all --cuts 12|34 1|234 13|24 --log-level DEBUG
  ```

  ログは `logs/verify/verify_all_*.log` に保存されます。`--fail-fast` で最初の失敗で停止、`--format json` で JSON 出力も可能です。

- 再構成チェックに「自己反証」モードを加えて、改ざん時に必ず diff!=0 になることを確認する:

  ```bash
  PYTHONPATH=src python -m young_simplex.cli.verify_all --self-check
  ```
  デフォルトですべてのカット (12|34, 1|234, 13|24) に対して自己反証を行い、13|24 では構造的 2×2 ブロックを 1 箇所改ざんする追加チェックも含みます。

- ブロックから導かれる PPT 不等式を 4-qutrit_PPT_Note_2025.pdf の式と突き合わせる:
  ```bash
  PYTHONPATH=src python -m young_simplex.cli.verify_all --ineqs
  ```

- 各カットの PPT 不等式をテキスト/TeX で出力する:
  ```bash
PYTHONPATH=src python scripts/export_ppt_inequalities.py --cut 13|24 --format tex
```
# Redundancy of the exceptional 13|24 determinant
```
PYTHONPATH=src python scripts/prove_det26_implication.py --log-level INFO
  ```

## Note on structural 2×2 blocks for the crossed cut (13|24)
Partial transposes for the crossed bipartition 13|24 decompose into structural 2×2 blocks that represent equivalent invariant subspaces but may differ by basis permutations or sign conventions. The verification therefore compares these blocks via spectral data rather than demanding literal entrywise identity, which would be basis-dependent and mathematically irrelevant.

- For any 2×2 block \(B\), the eigenvalues (and hence its characteristic polynomial) are completely determined by \(\operatorname{tr}(B)\) and \(\det(B)\). In practice, the PPT inequality for the crossed cut is fully captured by \(\det(B)\) once the 1×1 slices enforce nonnegativity of the diagonal entries.
- PPT feasibility depends only on eigenvalues, so determinant-based checks are sufficient to reproduce the inequality quoted in the accompanying paper.
- All computations in this verification pipeline are symbolic—no floating-point arithmetic or numerical approximation is used—so the equality checks are exact.

## Determinant-only verification for the crossed cut (13|24)

### Purpose
For the crossed bipartition 13|24, the verification step is designed specifically to reproduce the analytic PPT inequality reported in the paper.

### Role of 2×2 blocks
- The partial transpose for 13|24 produces structural 2×2 blocks whose shared structure encodes the nontrivial PPT constraint.
- These blocks carry the information needed to reconstruct the inequality.

### Why determinant is sufficient
- The analytic PPT condition depends only on the determinant of each structural 2×2 block.
- Positivity of the diagonal entries is already ensured by the accompanying 1×1 blocks, so no extra trace constraint is needed.
- Verifying that every structural 2×2 block has the same determinant is enough to recover the paper’s condition (e.g., \(w_4 \cdot w_{31} \ge 0\)).

### What is intentionally not checked
- Entrywise equality of the 2×2 blocks.
- Equality of trace.
- Full eigenvalue matching or spectral classification beyond the inequality itself.

### Exactness
All determinant comparisons are symbolic and exact; no approximations are introduced when matching the derived inequality to the analytic form.

## テスト
依存パッケージをインストールした環境で、プロジェクトルートから実行します。
```bash
python -m pytest
pytest -q
```

## 依存関係
- `sympy` と `youngsym` はコード実行に必須です。`pip install sympy youngsym` などで
  事前にインストールしてください。

## メモ
- `src` 配下は `youngsym` など外部モジュールを読み込む前提です。
- 解析用の補助スクリプトは `scripts/` に集約し、出力物は `logs/` に分離しました。
- 実行時に生成されるログはリポジトリには含めていないため、必要に応じて `logs/verify/` を作成してください。
