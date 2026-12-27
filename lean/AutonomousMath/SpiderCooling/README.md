# クモ型木の冷却数を Lean 4.36.0 で検証する

このディレクトリで `python verify.py /path/to/lean` を実行する。主定理が依存する公理は `propext`、`Classical.choice`、`Quot.sound` に限られる。Examples.lean には小さい木の実行例を入れた。

## 主定理

[Input65.lean](Input65.lean) の `Cooling65.Packing.Clock.solution` は、正の腕長の配列から冷却数と各閾値の答えを計算する。両方について、計算の正しさと頂点数による多項式の費用上界を証明した。費用は固定長処理を一単位とし、可変長の反復を数える。通常のワード RAM との対応は[計算モデルの説明](CLOCK.md)を参照。閾値が2以下の場合、費用を記録する判定器では頂点数との比較だけで答えが決まる。

## 正しさの証明で使う判定器

[Cooling65.lean](Cooling65.lean) の `Cooling65.Packing.coolingCorrect65` は任意のクモ型木 S について、計算した回数を実現する冷却過程が存在し、あらゆる冷却過程がその回数以下であることを証明する。`decideCorrect65` は任意の自然数 q での判定の正しさを与える。q が頂点数を超えれば棄却し、q が 2 以下のときだけ直接探索を使い、それ以外では四群の動的計画を使う。最大値は頂点数から降順に探索する。[数学的証明](../../../research_notes/002-spider-cooling/PROOF.md)では二分探索を使うが、ここでは高々頂点数と同じ回数だけ判定する。表のサイズが非常に大きいので実用計算向けではない。

### 解説と Lean の記号の対応

| 量 | [数学的証明](../../../research_notes/002-spider-cooling/PROOF.md) | Lean |
| --- | --- | --- |
| 判定する回数 | $T$ | $q=T$ |
| 最初の時刻 | 1 | 0 |
| 最後の二点に共通の時刻 | $h=T-1$ | $h=q-2$ |

解説で中心を使わないときの切断位置を表す $q$ は、Lean の閾値 $q$ とは別の量である。

## 検査済みの主張

* **[Decision.lean](Decision.lean)、Cooling65.run_iff**　任意本・任意の正整数長を持つクモ型木で、判定器 run が真になることと q 回以上冷却を続けられることが同値。P63 の冷却集合から始めて最終伝播も含む。添字は 0 始まり。腕 0 は中心専用の記号。run は腕の割当を全探索する独立の検算用判定器であり、腕数が d なら各切断で (d+1)^q 通りの候補がある。小例の検算には [Python 版](../../../computational/002-spider-cooling/src/spider.py) を使える。
* **[Arm.lean](Arm.lean)、[Spider.lean](Spider.lean)、[Capacity.lean](Capacity.lean)**　各腕の必要十分長、辺の伝播から計算した距離、深さの代わりに一本の共通切断と腕の割当を使う決定条件を証明。Arm.ordered に当たる Cooling65.ordered では、両極値を取る点で深さ方向を三つの区間に分け、補正した座標への単射で必要長を得た。容量に収まれば、時刻順または逆順の直接構成で実現する。
* **[Bands.lean](Bands.lean)**　3回以上の実際の過程から中心使用か半整数の切断に正規化し、中心と末尾を除く時刻が深さ下限 j+e の左右の列に入ること。**[Bridge.lean](Bridge.lean)** の arm_iff は個数・両端の要約が与えられた腕の収容可能性と、予約数を含む費用式を結ぶ。charge_mono は両列の区間を前に移したときの単調性。
* **[Columns.lean](Columns.lean)、[Frontier.lean](Frontier.lean)**　同じ列で最大順位の小さい腕から詰める intervalize、各腕の時刻の要約条件から最小スコアの合法な配置を取り出す packRows。
* **[Moves.lean](Moves.lean)、[Plans.lean](Plans.lean)、[Normal.lean](Normal.lean)**　分割腕の交差と長さの逆転に対する区間全体の交換を証明。対象二本に加えてその間の全腕の位置、重なり、移動量の保存、費用制約も検査する。目的関数は分割腕の終点和だけで足り、原稿の辞書式最小化を簡略化した。normalForm、growth、fourGroups で順序、長さの分離、境界の成長率まで得る。
* **[Sorting.lean](Sorting.lean)**　空き区間での貪欲法の完全性、挿入ソートによる腕順の入れ替えの正当性。**[Frontier.lean](Frontier.lean)** の liveBound は境界を備えた群番号付けと長さ順の未完群の条件から未完群数を 4 以下と示す。memoBound は 57 フィールドの各値が 0..N に収まるキーの有限符号化と (N+1)^57 の上界。

## 二列に帰着した後の動的計画法

対象は予約位置を除いた二列（Track）、深さのずれ e、群数 r、通常の腕長列 xs、整数レジスタ上限 N。ここでの $N$ はレジスタの上限を表す。頂点数を $n$ とすると、$h\le n$ のもとで [Budget65.lean](Budget65.lean) の `billBound65` は `cap65` が $4n$ 以下であることを使う。

* **[Queue.lean](Queue.lean)**　Full は過去三群より前に戻らない制約を持つ全群表、Window は直近四群のみを保持する実装。古い欄を消すときに未処理の区間や分割腕が残らないことを示して両者の同値性を証明。gapDecision は個別の空き区間で、実際の終端を超えない貪欲更新がちょうど許される割当を実現することを示す。
* **[Tickets.lean](Tickets.lean)、[Online.lean](Online.lean)**　各腕の用途を分割用、六つの空き区間の一つ、未使用のいずれかとする。assignedOrder は腕を消費する順に群番号が四つ以上戻らない条件。Fits は分割用の一本と各区間への部分列で要求を満たす条件。onlineAssignments は進捗に応じて次の群を選ぶ計算と、この用途指定の存在との同値性。
* **[States.lean](States.lean)、[Decode.lean](Decode.lean)、[Table.lean](Table.lean)**　進捗、残り腕数、残り反復回数など五個と 4×13 個のレジスタに対して整数キーを実装。各遷移で範囲が保たれ、キーから元の状態を復元できる。全キーを持つ表を反復回数ごとにボトムアップで作り、一段前の参照で正しい判定が得られることを bottomUp_iff で証明。
* **[Factory.lean](Factory.lean)**　許容する分割腕の候補を四つの添字で列挙。終端群を指定する場合も含む。optionBounds は選択の健全性、choose_split と choose_tail は収容範囲内の任意の候補の列挙を証明。solve_iff はこの具体的な二列の動的計画と Trace, assignedOrder, Fits を満たす割当の存在が同値であることを示す。
* **[Reduced.lean](Reduced.lean)、[Grading.lean](Grading.lean)**　最適区間配置と順序付けた分割境界の列を与えると、grading で群を付番し、対応する腕列で四群制約を保証できる。certifiedPlan は各腕にラベルが付いて要求を満たしていれば制約を明示的に課さずに受理できることを示す。work はテーブル作成時のセル書込数と一セルあたりの最大候補数の積を N(N+1)^57((N+1)^4+29) 以下と評価する。リストの線形参照、ビット演算等の実行時間そのものを数えた式ではない。
* 密な表を実際に確保する solve は計算量の証明用で、小入力にも使わない。小さい例を動かす場合は search を使う。search_eq は同値性を保証する。Reduced.lean に四つの小例を収録。

## 二列への変換と復元

* **[Ranks](Ranks.lean)、[Summary65](Summary65.lean)、[Reserve](Reserve.lean)**　回数を q = h+2、h ≥ 1 とする。最後の二回の腕番号を x,y として記録する。中心を表す 0 や同じ腕の二度の使用も扱う。exactCharge で残りの時刻を左右の列に分解した費用と元の必要長の一致を証明し、playBook で合法な区間配置を得る。
* **[Fill](Fill.lean)、[Restore](Restore.lean)**　各列の区間が重ならず幅の総和が列長に等しければ、すべての順位に腕を割り当てられる。左列を反転し、中心と末尾二回を復元して bookAllocation を証明した。intervals_iff は元の過程と合法配置の存在の同値、optimal_iff は run の受理と最適配置の存在の同値である。
* **[Books](Books.lean)**　切断と末尾の選択を網羅し、腕数 d に対し候補数は 2(h+1)(d+1)² 以下。decideBooks は各候補の最適配置の存在を判定する関数を引数に取る合成定理。下記の sweepCorrect65 で全候補を合わせた判定と元の過程を結び付けた。
* **[CutOrder](CutOrder.lean)**　fullCuts は末尾で使わない分割腕を左の開始位置で整列し、全該当腕を過不足なく含む Cuts を構成する。最適性から右でも順序が一致し、境界数は腕数以下。
* **[Holes](Holes.lean)、[Runs65](Runs65.lean)**　列内で予約した二つの区間を順に与える。幅ゼロも許す。exactRanks は残った順位全体を Track で表す。block_iff は正幅の区間が列内で両予約と交わらないことと、動的計画の Block で表現できることの同値を示す。
* 独立検査は `python -B ../../../computational/002-spider-cooling/tests/books.py` で再実行できる。腕数 1～3、h = 1～6 の全744候補別に、任意割当と連続区間割当の必要腕長ベクトルの極小集合を比較した。93,480 割当を検査した。

## 予約と動的計画の接続

* **[Frame65](Frame65.lean)、[Frames](Frames.lean)、[SplitBlocks](SplitBlocks.lean)**　末尾の二時刻が同じ腕を指す場合は一度だけ予約し、中心や重複分には空区間を使う。各列で幅ゼロの区間を右端に移してから並べ、予約分を除く。各 Book の予約候補を網羅し、個数が (h+1)^8 以下であることを証明。分割腕は両列で Block になり、腕の前後関係を保つ。
* **[Cap65](Cap65.lean)、[Route65](Route65.lean)、[Untrace65](Untrace65.lean)**　最適配置から分割腕をすべて並べ、動的計画の選択列 Trace を終端まで作る traceOfBest65 を証明。逆に routeOfTrace65 は受理に用いる Trace から分割区間を復元する。ここではまだ、分割腕や隙間にどの長さの腕を割り当てるかを指定していない。
* **[Sweep65](Sweep65.lean)、[Trial65](Trial65.lean)**　切断、末尾腕、予約区間、分割腕数を列挙する sweep65 を定義。sweep_iff65 は受理を「分割区間の列と、整列した残りの腕の長さに対応し assignedOrder と Fits を満たすラベル列が存在する」と同値にする。trial_eq65 は表を確保しない再帰的な検算版との一致を保証する。再帰版の実行時間に多項式の保証はない。実行例は一腕の小さい道に限った。
* **[Budget65](Budget65.lean)**　n = 1 + 腕長の総和、h ≤ n のとき、レジスタ上限 cap65 は 4n 以下。totalBound65 は全候補を調べる場合の表のセル書込数にセルごとの最大候補数を掛けて合計した量を poly65(n) 以下と評価する。候補の列挙や旧表の走査を含む費用は [CLOCK.md](CLOCK.md) にまとめた。
* **[Chunks65](Chunks65.lean)、[OneChunk65](OneChunk65.lean)、[Locate65](Locate65.lean)**　各隙間を高々三つの連続部分に分けたときの順位集合を同定。予約除去後も連続な正幅区間が切れ目をまたがないこと、分割腕の群番号がその添字に等しいこと、片側腕が分割腕より前にある条件と群番号の大小が一致することを証明した。

## 動的計画の正しさ

* **[Lane65](Lane65.lean)、[Slot65](Slot65.lean)、[Window65](Window65.lean)、[Assign65](Assign65.lean)、[GapCover65](GapCover65.lean)**　各順位の群と作業を一意に定める。最適配置の片側腕は、直前の分割腕の終端と次の分割腕の始端の間に収まり、一つの連続区間に属する。全ての空き順位を対応する腕が覆うことも示した。
* **[OrderGap65](OrderGap65.lean)、[Tag65](Tag65.lean)、[Forward65](Forward65.lean)**　区間の左端を覆う腕を一つずつ取り除き、Steps を作る。長さ順に並べ直しても被覆可能であり、群の順序制約も成立する。sweepComplete65 は元の過程が可能なら動的計画が受理することを証明する。
* **[Undo65](Undo65.lean)、[Region65](Region65.lean)、[Local65](Local65.lean)、[Merge65](Merge65.lean)**　同じ長さの腕も個々の番号に戻し、各群と作業の組ごとに Steps から区間を構成。分割作業には必要長を満たす腕を一本だけ使う。作業別の被覆が互いに交わらず全順位を尽くすことを示す。
* **[Join65](Join65.lean)、[Tile65](Tile65.lean)、[Correct65](Correct65.lean)**　予約した腕を戻し、各列で重複も欠落もないことから幅の総和を復元した。sweepCorrect65 は h ≥ 1 で sweep65 S h の受理と h+2 回の冷却過程の存在が同値であると述べる。ここまでの双方向変換に未証明の仮定はない。

## 旧表の走査回数

[Probes65.lean](Probes65.lean)、[Scan65.lean](Scan65.lean)、[ScanAll65.lean](ScanAll65.lean) では、各セルを旧表への照会と定数の論理和に変換する。照会を短絡せず全て評価し、各リスト参照で調べた cons と nil の回数を記録する。checkEq65 は計数付きの実装と元の各候補の判定が一致することを証明する。scanTotalBound65 は h ≤ n のとき全候補・最終参照を含む旧表の走査回数の総和を scanPoly65(n) 以下と評価する。

## 全体の費用

Meter65、ClockRow65、ClockTable65、ClockKeys65、ClockSweep65、ClockMax65、Poly65、Input65 が入力から最大値までをつなぐ。Words65 は入力の範囲外になりうる候補を検査する際の順位、費用、アドレスの評価を含む。詳しくは [CLOCK.md](CLOCK.md) を参照。各ファイルに記載した公理依存を含めて再検査するには、このフォルダーで `python verify.py /path/to/lean` を実行する。外部ライブラリは不要である。
