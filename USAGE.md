# 研究成果の読み方と更新方法

[成果一覧](CONTENTS.md)から研究を選び、同じ番号の論文・解説・検証コードを参照してください。日付フォルダー `20261227/` は旧リンク用です。今後の成果も同じリポジトリに追加します。

## 読む・引用する

| 成果 | 英語論文 | 日本語の解説 | 引用情報 |
| --- | --- | --- | --- |
| 001 · Lights Out | [PDF](preprints/001-lights-out/paper.pdf) | [証明](research_notes/001-lights-out/) | [CITATION.cff](preprints/001-lights-out/CITATION.cff) |
| 002 · クモ型木 | [PDF](preprints/002-spider-cooling/paper.pdf) | [証明](research_notes/002-spider-cooling/PROOF.md) | [CITATION.cff](preprints/002-spider-cooling/CITATION.cff) |
| 003 · マルコフ連鎖の同一性検定 | [PDF](preprints/003-markov/paper.pdf) · [DOI](https://doi.org/10.5281/zenodo.25698267) | [解説](research_notes/003-markov/) | [CITATION.cff](preprints/003-markov/CITATION.cff) |
| 004 · 平面グラフと局所近傍 | [PDF](preprints/004-planar/paper.pdf) · [DOI](https://doi.org/10.5281/zenodo.25698285) | [解説](research_notes/004-planar/) | [CITATION.cff](preprints/004-planar/CITATION.cff) |
| 005 · 四面体の準測地線 | [PDF](preprints/005-tetrahedron/paper.pdf) · [DOI](https://doi.org/10.5281/zenodo.25698290) | [解説](research_notes/005-tetrahedron/) | [CITATION.cff](preprints/005-tetrahedron/CITATION.cff) |

特定の結果を引用する場合は、各論文の著者・表題・版を使います。その版に DOI があれば併記し、未登録なら対象コミットへの固定リンクを使います。[ルートの引用情報](CITATION.cff)はリポジトリ全体のものです。

001・002 の版（0.1.0-rc1）を引用するときは [001 の DOI](https://doi.org/10.5281/zenodo.25697964) または [002 の DOI](https://doi.org/10.5281/zenodo.25698018) を使います。全版共通の DOI は各論文の README に記載しています。

## 手元で確かめる

Python 3.10 以上を用意し、リポジトリ直下で実行します。以下は 001 の例です。ほかの成果は番号を置き換えます。全件を検査するときは番号を省略します。

```sh
git clone https://github.com/wowowo-wo/autonomous-math-research.git
cd autonomous-math-research
python verify.py 001 --quick
python verify.py 001 --tests
python verify.py 001 --lean /path/to/lean
```

| コマンド | 確認できること |
| --- | --- |
| `--quick` | 各成果の `SHA256SUMS` に記載されたファイルが記録と一致するか |
| `--tests` | 上記に加え、Python による有限例の計算が再現するか |
| `--lean` | 上記に加え、空の一時ディレクトリで Lean 証明を再ビルドし、検証スクリプトが指定した公理依存の検査に合格するか |

003〜005 は各証明のディレクトリで `lake exe cache get` を実行した後、ルートで `python verify.py 003 --lean433 /path/to/lean` のように Lean 4.33.1 を指定します。詳しくは[再現手順](REPRODUCING.md)を参照してください。

001 と 002 の場合は、最後のコマンドに Lean 4.36.0 の実行ファイルを指定します。PATH にあれば `python verify.py 001` でも実行できます。PowerShell では、たとえば `python verify.py 001 --lean "C:\Lean\bin\lean.exe"` のパスを実際の場所に置き換えます。

[主要定理の一覧](lean/CONTENTS.md)から Lean の宣言を確認できます。001 の反例は二つのコンパイル済み計算に依存します。002 のワード RAM との対応は文書で論じています。原問題との対応、先取性、人手による検証については[検証範囲](AI_DISCLOSURE.md)を参照してください。

## 研究を追加・改訂する

同じ結果の修正では既存の番号を維持します。新しい独立した成果には、一覧と作業中の変更を確認して未使用の次の番号を付けます。番号の再利用や日付別の新規フォルダー作成は避けます。

1. [AI・保守担当者向け手順](AGENTS.md)に沿って、英語原稿、Lean、検算、日本語解説を対応づけます。
2. 論文のディレクトリで `tectonic paper.tex` を実行し、生成した PDF と引用情報を確認します。
3. 変更したファイルだけをステージし、差分を確認してからハッシュを更新します。検査で不一致が出たら、先に原因を調べます。
4. 対象の検証を実行し、[履歴](history.md)と目録を更新します。Zenodo は独立した研究成果ごとに登録し、同じ成果の改訂は同じレコードの新版として扱います。

## English quick start

Use the [catalogue](CONTENTS.md) to find a result and the [theorem index](lean/CONTENTS.md) to locate its Lean declarations. Run the commands above from the repository root. Omit the ID to check every result. See [reproduction details](REPRODUCING.md) and [maintenance instructions](AGENTS.md). Cite the version of the individual preprint you used.
