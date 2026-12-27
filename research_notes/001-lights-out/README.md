# 正方形の Lights Out で、盤面を変えない押し方は何通りあるか

ボタンを押すと、その位置と上下左右のランプが反転する。各ボタンを押す回数は偶奇だけが効くので、押す位置の集合を一つの「押し方」とする。$5\times5$ の盤で、最後に全てのランプが元の状態に戻る押し方は、何も押さない場合を含めてちょうど4通りある。辺長が $17,53,161,\ldots$ と増えても、この数は変わらない。

押し方を二元体 $\mathbb F_2$ 上のベクトルとみなす。盤面を変えない押し方は、押し方を各ランプの反転回数の偶奇に写す線形写像の核をなす。辺長 $n$ のときの核の次元を $d_n$ と書くと、押し方の総数は $2^{d_n}$ である。

[Boyles, *Resolution to Sutner’s Conjecture*, §5](https://arxiv.org/pdf/2202.09878#page=6) の二つの予想に対し、次の結果を得た。

* **予想5.1の証明**　任意の正整数 $k$ について $d_{2\cdot3^k-1}=2$ である。したがって核の次元が2の辺長は無限にある。[Basis71.lean](../../lean/AutonomousMath/LightsOut/Basis71.lean) の `conjecture51` と `infinitelyMany` がこの二つの主張に対応する。
* **予想5.2の反例**　予想は、21で割り切れない奇数 $a$ と正整数 $k$ に対して $d_{a^k-1}=d_{a-1}$ が成り立つというものだ。ところが $a=57,\ k=2$ とすると $d_{56}=0$ かつ $d_{3248}>0$ となる。

いずれも Lean 4.36.0 で形式検証した。結果や原問題との対応は人手で検証していない。最悪の場合の最短手数（OEIS A353071）は対象外である。

## 予想5.1の証明

### 二つの押し方から基底を作る

$n=2\cdot3^k-1$ とする。座標 $i,j$ は1から $n$ までとし、位置 $(i,j)$ を押すとき $f(i,j)=1$、押さないとき $f(i,j)=0$ とする。盤外の値は全て0とする。各ランプが偶数回だけ反転する条件は
$$
f(i,j)=f(i-1,j)+f(i+1,j)+f(i,j-1)+f(i,j+1)
$$
である。加算は $\mathbb F_2$ で行う。[Reflect.lean](../../lean/AutonomousMath/LightsOut/Reflect.lean) ではこの条件と境界条件を `QuietSquare` にまとめ、引数に $n+1$ を渡す。

押し方 $P$ では $i$ が3の倍数でなく、かつ $j$ が奇数の位置を押す。$Q$ は $P$ の行と列を入れ替えたものとする。外枠の座標 $0,n+1$ はともに6の倍数なので、これらの規則を外枠まで延ばすと値は0になる。[Patterns.lean](../../lean/AutonomousMath/LightsOut/Patterns.lean) は $P,Q$ とその和が上の方程式を満たすことを示す。

位置 $(1,1),(1,2)$ での値は $P$ では $(1,0)$、$Q$ では $(1,1)$ である。したがって、任意の解 $f$ とこの二点で一致する線形結合は
$$
\bigl(f(1,1)+f(1,2)\bigr)P+f(1,2)Q
$$
に限られる。残るのは、この二点で一致すれば盤全体でも一致することの証明である。

### 反射で得た周期を12まで縮める

外枠を軸に縦横の反射を繰り返すと、解を平面全体に延長できる。反射軸の両側で同じ値が現れて互いに打ち消し合うので、軸上でも方程式が成り立つ。両軸方向に $2(n+1)=4\cdot3^k$ が周期となる。以下では12も周期であることを示す。最小周期を求める必要はない。

第一軸に沿って距離 $r$ だけ正負の方向に平行移動した二つの関数の和を $X(r)f$ と書く。第二軸についても $Y(r)f$ を同様に定める。もとの方程式は $(X(1)+Y(1))f=f$ である。平行移動は可換で、標数2では二乗したときの交差項が消える。したがって $r$ が2の冪なら $(X(r)+Y(r))f=f$ が成り立つ（[Radii.lean](../../lean/AutonomousMath/LightsOut/Radii.lean)）。

両軸に共通の周期が $3p$ で、$p=4\cdot3^{s+1}$、$s\ge0$ とする。[Lift.lean](../../lean/AutonomousMath/LightsOut/Lift.lean) の合同式によれば、$A=4^{3^s}$ は $A=1+3^{s+1}u$、$u\equiv1\pmod3$ と書ける。よって $4A,4A^2$ は $3p$ を法としてそれぞれ $4+p,4-p$ に合同である。どちらも2の冪なので、対応する方程式を加えると右辺が消え、
$$
C=X(p)X(4)f=Y(p)Y(4)f
$$
を得る。

周期が $3p$ なので $X(p)^2=X(2p)=X(p)$ となり、$Y(p)$ も同様に冪等である。したがって $X(p)C=Y(p)C=C$ である。$C$ は $f$ の平行移動の和だから、上の二つの方程式は $C$ に対しても成り立つ。再び加えて冪等性を使うと $X(4)C=Y(4)C$ となる。一方、距離4の方程式は $C=X(4)C+Y(4)C$ なので $C=0$ である。

$g=X(p)f$ とおくと $X(4)g=0$ であり、第一軸方向に8が $g$ の周期となる。$2p$ は8の倍数だから $X(p)g=0$ である。冪等性から $X(p)g=g$ でもあるので、$g=0$ を得る。つまり $f$ の第一軸方向の周期には $2p$ と $3p$ があり、その差 $p$ も周期となる。第二軸でも同じ議論が成り立つ。この操作を繰り返すと周期12に達する（[Descent.lean](../../lean/AutonomousMath/LightsOut/Descent.lean)、[Twelve.lean](../../lean/AutonomousMath/LightsOut/Twelve.lean)）。

### 左上の二点が盤全体を決める

$n+1\equiv6\pmod{12}$ だから、第6行と第6列の値は外枠と同じく全て0である。これで左上の $5\times5$ の部分を独立に調べられる。[Strip.lean](../../lean/AutonomousMath/LightsOut/Strip.lean) は最初の行の $2^5=32$ 通りを調べ、境界条件のもとで最初の二点が残りの三点を決めることを示す。

方程式を次の行の値について解けば、隣り合う二行から次の行が決まる。第0行は全て0なので、まず幅5の帯全体が決まり、列と行を入れ替えて同じ漸化式を使えば盤全体が決まる（[Quadrant.lean](../../lean/AutonomousMath/LightsOut/Quadrant.lean)、[Reduce71.lean](../../lean/AutonomousMath/LightsOut/Reduce71.lean)）。よって核の元は $0,P,Q,P+Q$ の4通りである。これが [`explicitBasis`](../../lean/AutonomousMath/LightsOut/Basis71.lean) の結論である。

## 予想5.2の反例

最初の行を $x$ とし、上と同じ漸化式で第 $n+1$ 行まで進める。この最後の行を $F_n(x)$ と書くと、下側の境界条件は $F_n(x)=0$ となる。[BoxBits.lean](../../lean/AutonomousMath/LightsOut/BoxBits.lean) と [Kernel71.lean](../../lean/AutonomousMath/LightsOut/Kernel71.lean) の `bitsIff`、`trivialIff` は、行をビット列で表すこの計算と、各位置での方程式を結び付ける。

辺長56では、[Boyles.lean](../../lean/AutonomousMath/LightsOut/Boyles.lean) で線形写像 $G$ を構成し、全ての標準基底ベクトル $e_i$ について $G(F_{56}(e_i))=e_i$ を確認する。線形性により $G\circ F_{56}$ は恒等写像だから、$F_{56}(x)=0$ なら $x=0$ である。辺長3248では、同じファイルに具体的な非零の初期行 `seed` を与え、$F_{3248}(\mathrm{seed})=0$ を確認する。

したがって、元が一つしかない辺長56の核から、少なくとも二つの元を持つ辺長3248の核への全射は存在しない。次元が等しければ全単射が存在するので、これで予想の等式は破れる。[`conjecture52_false`](../../lean/AutonomousMath/LightsOut/Kernel71.lean) は全射が存在するという必要条件を反証する。別途 [Python](../../computational/001-lights-out/counter.py) で得た $d_{3248}=36$ という値は、Lean の証明には使っていない。


## 再検証

リポジトリ直下で `python verify.py 001 --lean /path/to/lean` を実行する。[英語論文](../../preprints/001-lights-out/paper.pdf)と[独立した検算](../../computational/001-lights-out/)も参照。
