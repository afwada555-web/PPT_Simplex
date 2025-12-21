# PPT_Simplex

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.18005754.svg)](https://doi.org/10.5281/zenodo.18005754)

4-qutrit PPT (Positive Partial Transpose) 検証用のスクリプト群です。
解析・検証用に最小限のソースコードで構成されており、有理数演算のみを用いた検証と、ログ・テストによる再現性を確保しています。

## 📁 フォルダ構成（PPT_Simplex）

```text
PPT_Simplex/
├─ src/             # 解析・検証用のコア実装
├─ scripts/         # CLI エントリーポイントおよび補助スクリプト
├─ tests/           # SymPy ベースの回帰テスト
└─ logs/verify/     # 検証ログの出力先（実行時に生成）
```

## 📦 依存関係 (Dependencies)

実行には以下のパッケージが必要です。

```bash
pip install sympy
python -m pip install -U pip
python -m pip install pytest
```
* **sympy**: 記号計算・有理数演算に使用
* **pytest**: 
## 🚀 使い方 (Usage)

プロジェクトルートに移動し、`src` ディレクトリにパスを通した状態で実行してください。

### 1. 検証の実行 (Verify All)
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
ブロックから導かれる PPT 不等式を、プレプリント (`4-qutrit_PPT_Note_2025.pdf`) の式と突き合わせます。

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

📝 技術的な補足: 交差カット (13|24) の検証について交差バイパーティションである 13|24 の検証工程は、文中で報告されている解析的な PPT 不等式を再現することを主眼に置いて設計されています。2×2 ブロックの役割交差バイパーティション 13|24 の部分転置は、構造的な $2 \times 2$ ブロックへと分解されます。これらは等価な不変部分空間を表していますが、基底の置換や符号の取り方によって、見かけ上の表現が異なる場合があります。行列式のみによる検証本検証では、成分ごとの厳密な一致を求めるのではなく、スペクトルデータ（固有値情報）を通じた比較を行っています。固有値と行列式: 任意の $2 \times 2$ ブロック $B$ において、その固有値はトレース $tr(B)$ と行列式 $\det(B)$ によって決定されます。十分性: 対角成分の非負性は $1 \times 1$ ブロックによって別途保証されるため、PPT 条件の成否は行列式のみに依存することになります。結論: したがって、すべての構造的 $2 \times 2$ ブロックが同一の行列式を持つことを確認すれば、論文中の条件（例: $w_4 \cdot w_{31} \ge 0$）を再現する上で十分と言えます。あえて検証の対象としていない項目$2 \times 2$ ブロックの成分ごとの完全一致（基底に依存するため）。トレースの一致。計算の本検証パイプラインにおける計算は、すべて 記号的（symbolic） に行われています。浮動小数点演算や数値近似は一切使用していません。

## ⚠️ メモ
* **ログ**: 実行時に生成されるログファイルはリポジトリに含まれていません。必要に応じて `logs/verify/` が自動生成されます。
* **環境変数**: 外部モジュール読み込みのため、常に `PYTHONPATH=src` (または適切な環境変数設定) を確認してください。
