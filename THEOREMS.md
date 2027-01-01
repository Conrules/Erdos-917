# A guide to the Lean theorems for Erdős 917(ii)

The question is whether $f_6(n)/n^2$ tends to $1/4$, where $f_6(n)$ is the maximum number of edges in a six-critical graph of order $n$. This guide distinguishes results for every such graph from results requiring additional hypotheses. Unqualified theorem names in the links use the namespace `Erdos917`.

## What the unconditional proof gives

For the strict extremal function and for the version allowing isolated vertices, the development proves

$$
\frac14 \le \liminf_{n\to\infty}\frac{f_6(n)}{n^2}
\le \limsup_{n\to\infty}\frac{f_6(n)}{n^2}
\le 0.3021.
$$

The remaining difference between the two outer bounds is $0.0521$. The inequalities alone do not establish convergence.

| Lean theorem | Hypotheses and conclusion |
| --- | --- |
| [`maximum_lower`](Erdos917/SixMaximum.lean) | For $n\ge11$, the strict maximum satisfies $4f_6(n)+6n\ge n^2+57$. |
| [`edgeMaximum_eq`](Erdos917/RunningMaximum.lean) | For every $n$, the maximum allowing isolates equals $\max_{m\le n} f_6(m)$. |
| [`density_3021`](Erdos917/Density3021.lean) | For every $\varepsilon>0$ and all sufficiently large $n$, every $n$-vertex graph with `EdgeCritical G 5` has fewer than $(0.3021+\varepsilon)n^2$ edges. |
| [`strict_density_3021`](Erdos917/Density3021.lean) | The same bound holds under `StrictCritical G 6`. |
| [`sixDensity_bounds_3021` and `edgeDensity_bounds_3021`](Erdos917/Extremal3021.lean) | The displayed bounds on the lower and upper limits hold under the two respective conventions. |
| [`sixAsymptotic_iff`](Erdos917/Extremal.lean) and [`edge_asymptotic_iff`](Erdos917/RunningMaximum.lean) | These give the reductions to the upper estimate and connect the asymptotic questions under the two conventions. |

The parameter 5 in [`EdgeCritical G 5`](Erdos917/Critical.lean) is the number of available colors after deleting an edge. The original graph has chromatic number six. The strict version also requires criticality under vertex deletion.

## How the density proof works

The proof retains a spanning subgraph $F\subseteq G$ satisfying [`Screened G F`](Erdos917/Screened.lean), at a loss of at most $\eta n^2$ edges for any fixed $\eta>0$ and sufficiently large $n$. Put $c_x=n-d_F(x)+4$. The identity

$$
\sum_x c_x=n^2+4n-2|E(F)|
$$

explains why a lower bound on costs gives an upper bound on edges. The proof uses two certificates.

1. The [first certificate](Erdos917/Cases778Total.lean) has 15,034 leaves. Under the low-cost hypothesis, [`triangleRate_776`](Erdos917/Triangle776.lean) proves the triangle gap stated below. The auxiliary price in the certificate is $0.778$. An allowance of $0.002$ leaves the rate $0.776$.
2. The [second certificate](Erdos917/Cases3958Total.lean) has 50,682 leaves. The initial inequalities come from a greedy triangle. [`Accounts.witness_program_cost`](Erdos917/WitnessTransfer.lean) transfers this finite calculation to graphs. The two steps meet in [`triangle_3021`](Erdos917/Density3021.lean).

For $n\ge2{,}000{,}000$, [`Screened.arcs_6042`](Erdos917/Density3021.lean) bounds $2|E(F)|$ by $0.6042n^2+4n$. Dividing by two, adding back the deleted edges and absorbing the linear term gives the stated asymptotic coefficient. The earlier [`density_30255`](Erdos917/Density30255.lean) uses a smaller certificate.

## When the coefficient is one quarter

Let $G_n$ be an eventually edge-critical six-chromatic graph sequence on $n$ vertices. Write $\mu(G)$ for the maximum number of **edges** in an induced matching. Such a matching has no additional edges of $G$ among its endpoints.

* [`ColumnElim.after_deletion`](Erdos917/ColumnDelete.lean) permits testing the fourth-power condition after removing any $o(n)$ vertices. [Details and the packing consequence](#the-fourth-power-condition-after-vertex-deletion) appear below.
* [`Variation.fourth_power`](Erdos917/VariationLimit.lean) proves that $\mu(G_n)^4\log\log n=o(n^2\log n)$ suffices. For example, this covers $\mu(G_n)=O(\sqrt n(\log n)^\gamma)$ for every fixed $\gamma<1/4$. See the [finite threshold](Erdos917/VariationThreshold.lean).
* [`Variation.with_exceptions`](Erdos917/VariationDelete.lean) allows $`B_n`=o(n)$, $K_n\ge\max(\sqrt n,30\mu(G_n))$ and $r_n=\mu(G_n-B_n)$. It suffices that $K_n=o(n)$ and $(r_nK_n)^2(1+\log\log(n/K_n))=o(n^2\log(n/K_n))$.
* [`Bias.cube_root`](Erdos917/BiasLimit.lean) proves that $\mu(G_n)^6=o(n^3\log n)$ suffices. Equivalently, $\mu(G_n)^2=o(n(\log n)^{1/3})$. The [finite threshold](Erdos917/BiasThreshold.lean) is explicit.
* [`Bias.with_exceptions`](Erdos917/BiasDelete.lean) allows $|B_n|=o(n)$ and $K_n\ge\max(\sqrt n,30\mu(G_n))$. With $r_n=\mu(G_n-B_n)$ the two conditions are $K_n=o(n)$ and $(r_nK_n)^3=o(n^3\log(n/K_n))$.
* [`Selector.fourth_root`](Erdos917/SelectorLimit.lean) proves that $\mu(G_n)^8=o(n^4\log n)$ suffices. Equivalently, $\mu(G_n)^2=o(n(\log n)^{1/4})$. The [finite statement](Erdos917/SelectorThreshold.lean) includes explicit constants.
* [`Selector.with_exceptions`](Erdos917/SelectorDelete.lean) allows a set $B_n$ of $o(n)$ vertices. Write $r_n=\mu(G_n-B_n)$ and choose $K_n\ge\max(\sqrt n,30\mu(G_n))$. It suffices to have $K_n=o(n)$ and $(r_n K_n)^4=o(n^4\log(n/K_n))$.
* [`Draw.double_log`](Erdos917/DrawLimit.lean) proves that $\mu(G_n)^2=o(n\log\log n)$ suffices. For example, this applies to any family with $\mu(G_n)=O(\sqrt n)$.
* [`Draw.bounded_product`](Erdos917/DrawProduct.lean) allows an exceptional set $B_n$ with $|B_n|=o(n)$. For $K_n=\mu(G_n)$ and $R_n=\mu(G_n-B_n)$ it suffices that $K_n=o(n)$ and $K_nR_n=O(n)$. The same file gives a more general criterion in `Draw.variable_product`.

Each theorem gives $|E(G_n)|<(1/4+\varepsilon)n^2$ eventually for every $\varepsilon>0$. These restrictions on the matching number are additional hypotheses. A general solution could also proceed by excluding dense graphs in the complementary range.

## Structural estimates and work in progress

* [`triangleRate_776`](Erdos917/Triangle776.lean) assumes `EdgeCritical G 5`, `Screened G F` and $\sum_x c_x<0.3958n^2$. It proves $c_a+c_b+c_c>p+0.776(n+2)$ for every triangle $abc$ of $F$ and every common lower bound $p\le c_x$. The rate is a gap in triangle costs.
* [`seven_four_cost`](Erdos917/StopSeven.lean) assumes `EdgeCritical G 5`, `Coupled G F`, $F\subseteq G$ and a four-clique in $F$. Let $S$ be the sum of $n-d_F(v)$ over its vertices, and let $C,D$ count vertices nonadjacent to exactly three or four clique vertices, respectively. Then $7n\le4S+C+3D+24$. [`stop_four_cost`](Erdos917/StopCost.lean) gives $19n\le11S+C+7D+72$.
* [`EdgePack.forced` and `EdgePack.repeated`](Erdos917/EdgePackForce.lean) describe a restriction on a possible counterexample. Given a density surplus, an induced matching bound and the finite size conditions in the source, the first theorem finds a triangle with robust induced matchings at two of its three links. The second theorem packs matchings at one link under additional size and load constraints.
* [`Accounts.shared_local_flow`](Erdos917/ShareLocal.lean) assumes a retained triangle, its matching data, a triangle cost rate and the indicated cost bounds. Two common real variables bound cross edges, missing pairs to the third class and the total missing pairs to two classes. The hypotheses and all seven conclusions are collected in `SharedFlow`.

## Further local estimates

These estimates are available separately from the proof of the upper bound above.

* [`Accounts.joint_row_set`](Erdos917/RankSet.lean) averages a rank inequality over choices of the third anchor. The resulting estimates use the same missing-pair counts as the other two shores.
* [`Concentration.Prices.charged`](Erdos917/DoubleArcs.lean) and [`Accounts.expanded_set`](Erdos917/ExpandedSet.lean) bound internal edges and count missing pairs when both classes are enlarged.
* [`ShoreData.private_tests`](Erdos917/WitnessShore.lean) separates private witnesses by their visible anchors and tests the resulting pairs against a third class.
* [`weighted_degree`](Erdos917/WeightedHoles.lean) bounds the weighted degree sum by $R(s-R)$ on $s$ vertices if nonnegative vertex weights have total $R$ and every clique has weight at most one. [`ShoreData.weighted_flow`](Erdos917/WeightedLocal.lean) applies it to missing pairs. [`RowShare.optimize_demand`](Erdos917/WeightedOptimal.lean) recovers a saving of $q^2+Hq/s$ when $s>0$, with $q$ the allocation for the class and $H$ its excess-cost budget.
* [`Pooled.certified`](Erdos917/PoolBridge.lean) permits the common neighbor to vary with a triple of vertices in the rectangle. [`pooled_rank`](Erdos917/PoolFinal.lean) combines this observation with cost bounds to lower-bound the number of missing pairs across two classes.
* [`AnchorTriple.fan_rank`](Erdos917/FanRank.lean) applies two rank estimates to the exclusive neighborhoods of an edge inside $N_F(b)$. [`FanTariff.threshold`](Erdos917/FanThreshold.lean) tests the combined cost and the combined missing degree of its endpoints. [`ShoreData.fan_flow`](Erdos917/FanFlow.lean) applies this test to the missing pairs from a set of additional rows.

## Independent sets from four anchors

Let $G$ be six-critical in the edge sense, and suppose $F\subseteq G$ satisfies `Coupled G F`. Fix a four-clique $v$ of $F$. Write $\ell_x=n-d_F(x)$, $S_4=\sum_i\ell_{v_i}$ and $L(x)=\{i:v_i x\notin E(F)\}$. Each pair of a center and a label realized by a [terminal conflict](Erdos917/StopHit.lean) counts once at its terminal vertex. Let $H$ be the [set of vertices with at least ten such pairs](Erdos917/MissSingle.lean).

* [`FourFrame.hidden_all`](Erdos917/MissLabels.lean) shows that every member of $H$ misses all four anchors. For any two members, [`Terminal.common_pair`](Erdos917/MissPair.lean) finds one anchor edge whose deletion forces both members into the color of the deleted edge. This proves [`FourFrame.heavy_independent`](Erdos917/MissShared.lean) in $G$.
* [`terminal_seven_cost`](Erdos917/MissSeven.lean) gives $7n\le4S_4+|\{x:|L(x)|=3\}|+3|H|+24$. The label incidence sum and a bound on neighbors in the singleton cells give [`terminal_mass` and `terminal_cost`](Erdos917/MissCost.lean).

$$
 |H|\ge5n-3S_4-16,\qquad \ell_z\ge9n-5S_4-28\quad(z\in H).
$$

Now fix a triangle in $F$. Write $U$ for the common neighborhood and $Z$ for the vertices adjacent to none of the triangle, both taken in $F$. Let $u=|U|$, $N=n+2$, $c_z=\ell_z+4$ and let $S$ be the sum of the three anchor costs. Choose $P\le c_z$ on $Z$. Let $Q$ count nonanchor vertices seeing precisely two anchors in $F$ and no member of $U$ in $G$. Put $D=9N-5S-P$ and $R=\sum_{z\in Z}(c_z-P)$.

The following choices for $A,B$ give a common estimate.

| Theorem | $B$ | Permitted $A$ |
| --- | --- | --- |
| [`AnchorTriple.volume_square`](Erdos917/MissTriangle.lean) | $3$ | $A\le5N-3S$ |
| [`AnchorTriple.reach_square`](Erdos917/MissTriangle.lean) | $5$ | $A\le7N+u+Q-4S-\lvert Z\rvert-5$ |

For every $r\ge5A+u-BD$,

$$
 20uA\le20B\left(R+\sum_{x\in U}c_x\right)+r^2.
$$

For a fourth anchor $x\in U$ the corresponding set $H_x$ lies in $Z$ by [`AnchorTriple.terminals_three`](Erdos917/MissCommon.lean). Its size satisfies $A-Bc_x\le |H_x|$ and [`AnchorTriple.terminal_reserve`](Erdos917/MissAccount.lean) gives $|H_x|(D-5c_x)\le R$. [`reserve_sum`](Erdos917/MissSquare.lean) uses a minimum-cost $x$ when $U$ is nonempty, so $R$ enters the bound only once even if the sets overlap.

## Combining different deletion colorings

Use the four anchors, $L(x)$ and $S_4$ from the preceding section. Write $C,D$ for the numbers of lists of sizes three and four. Let $A_i$ consist of the nonanchors with list $\{i\}$. The [partial coloring](Erdos917/FrameAnchor.lean) contains all four anchors as well as the vertices whose labels are certified by [forcing chains or barred colors](Erdos917/FrameSources.lean).

* [`FrameLabel.meet`](Erdos917/FrameUniform.lean) finds a single deletion in which two vertices with the same certified label must take the same color. The two certificates may come from different centers. The finite cases are [`open_pair_star` and `open_pair_meet`](Erdos917/FrameMeet.lean).
* [`FourFrame.part_colorable`](Erdos917/FrameAnchor.lean) gives a proper four-coloring on the resulting induced subgraph of $G$. [`FourFrame.no_anchor_stop`](Erdos917/FrameAvoid.lean) excludes charges at an anchor. [`frame_excess`](Erdos917/FrameCount.lean) counts the two-label vertices left out. [`four_colorable_part`](Erdos917/FrameSize.lean) bounds the total number of vertices left out by $4S_4-7n+2C+4D+12$.

Let $B_0$ count just the two-label vertices left out. For each $i$, put $R_i=\{z:i\in L(z),\,|N_G(z)\cap A_i|\ge2\}$. Then [`repeated_cost` and `cell_difference`](Erdos917/RepeatRows.lean) give

$$
 7n+B_0+\sum_i|R_i|\le4S_4+C+3D+12,\qquad
 \sum_{x\in P}|N_G(x)\setminus N_F(v_i)|\le\ell_{v_i}+|P|\,|R_i|
 \quad(P\subseteq A_i).
$$

The [weighted version](Erdos917/RepeatFour.lean) counts a repeat three times when the list has size three or four. A [repeat](Erdos917/CellRepeat.lean) precludes a terminal charge of that label and [uses three slots](Erdos917/RepeatBudget.lean) on a long list. For two-label lists, [`repeat_frame`](Erdos917/RepeatFrame.lean) makes the repeated contacts disjoint from the loss $B_0$. [`frame_exceptions_bound`](Erdos917/RepeatClean.lean) bounds one exceptional set for all four cells.

## An edge of minimum cost inside a neighborhood

Use $c_x=n-d_F(x)+4$ and $N=n+2$. [Choose a vertex $a$ of minimum cost and an edge $bc$ of minimum cost sum in its neighborhood](Erdos917/PivotPair.lean), with $A=c_a$, $B=c_b\le D=c_c$. When $n>0$ and the total cost is less than $n^2/2$, `exists_pivot` supplies such a triangle. Write $W=N_F(a)\setminus N_F(b)$. Subtract $A$ on the nonneighbors of $a$, $B$ on $W$, and $D$ on the common neighbors of $a,b$. Call the resulting residual $r_x$ and put $L=\sum_x r_x$.

* [Negative residuals](Erdos917/PivotPair.lean) occur only on $X=W\setminus N_F(c)$. Set $s=|X|$, $K=n-A-B+8$, $M(Y)=\sum_{x\in Y}\max(r_x,0)$, $H=M(V\setminus N_F(a))$, and $J=M(N_F(a))$.
* If $p$ is a cheapest neighbor of $a$ and $t=B-c_p$, then [the total negative part is at most $st$](Erdos917/PivotGap.lean). At least $K+t$ [common neighbors of $a,p$](Erdos917/PivotHigh.lean) have cost at least $D+t$. Thus [$J\ge(K+t)t$](Erdos917/PivotReserve.lean), with a further correction for common nonneighbors.
* For every $q\ge0$, [`Pivot.square`](Erdos917/PivotBudget.lean) gives $4q(H+(1-q)J-L)\le\max(s-qK,0)^2$. If $s\le qK$, then $H+(1-q)J\le L$.
* For $Y,Z\subseteq W$, [`Pivot.rectangle`](Erdos917/PivotWindow.lean) gives $(D-B)e_F(Y,Z)\le|Z|M(Y)+|Y|M(Z)$, counting ordered edges from $Y$ to $Z$. This includes $Y=Z$.

For a six-edge-critical $G$ and a coupled $F\subseteq G$, each four-clique containing $a$ has total cost $S$ satisfying

$$
 \max(5N-3S,0)\max(9N-5S-A,0)\le H.
$$

This [common bound for all four-cliques through one vertex](Erdos917/AbsentFour.lean) also applies with a lower bound on costs of nonneighbors in place of $A$, adjusting $H$ accordingly. If $2N-3A+10r>0$ and $3H+5r^2\le (2N-3A+10r)(5N-3S_0)$, [the tangent inequality](Erdos917/AbsentTangent.lean) gives $S\ge S_0$. For $Y\subseteq W$, $k\ge0$, $T\le D-B$ and $kT+|Y|\le k(S_0-A-3B)$, [`Pivot.tangent`](Erdos917/PivotTangent.lean) then gives

$$
 4|E(F[Y])|\le4k M(Y)+(|Y|-kT)^2.
$$

## Comparing three deletion colorings

Let $G$ admit no proper $k$-coloring. Take a $k$-coloring $f$ of $G-xy$ and two $k$-colorings $r,c$ obtained by deleting distinct edges. If $r(x)=c(x)\ne f(x)$, there is a simple path $x=x_0,\ldots,x_m$ in $G-xy$ with

$$
 f(x_j)\ne r(x_j)=c(x_j)=f(x_{j+1})\quad (j<m),\qquad r(x_m)\ne c(x_m).
$$

[`Overlay.three_deletions`](Erdos917/OverlayCritical.lean) proves this assertion. It follows from a list-coloring criterion that also applies to finite construction searches.

* Give each vertex $v$ the list $\{f(v),r(v)\}\cap\{f(v),c(v)\}$. Start with the singleton lists. Whenever a fixed neighbor has color $r(v)$, mark $v$ fixed as well. If $f$ is proper and $r$ is proper on the vertices where it agrees with $c$, [`Overlay.fixed_iff`](Erdos917/Overlay.lean) proves that the marked vertices are exactly those forced to keep their $f$-color. A single coloring changes all unmarked vertices simultaneously.
* [Following the implications](Erdos917/OverlayRoute.lean) produces a path without repeated vertices. When $d,f,r,c$ are all proper and the forced value at $x$ differs from each of the other three values there, [`Overlay.forced_spare`](Erdos917/OverlaySpare.lean) gives a path to a vertex with three distinct colors among the four maps. Before that vertex, $r=c=d$ and the next $f$-color is this common value.

## One-sided rank and private sets

A bridge certificate for $xy$ restricts the two shores to neighborhoods of witnesses $p,q$ so that $xy$ becomes a bridge. The following statements are in `Erdos917.ColumnElim`.

### The fourth-power condition after vertex deletion

Choose any $o(n)$ vertices $D_n$ and write $m_n$ for the maximum induced matching size **after** deleting them. Then

$$
m_n^4\log\log n=o(n^2\log n)
\quad\Longrightarrow\quad e(G_n)\le(1/4+o(1))n^2.
$$

See [`ColumnElim.after_deletion`](Erdos917/ColumnDelete.lean). The fourth-power condition involves no separate term for the matching number before deletion. The same file proves [`ColumnElim.fitted_subgraph`](Erdos917/ColumnDelete.lean) for a spanning subgraph containing all unfitted incidences in the retained test set.

More generally, [`ColumnElim.fourth_limit`](Erdos917/ColumnPower.lean) allows $m_n$ to be the residual private-set bound after removing $o(n)$ vertices and fitting a selected family at cost $o(n)$. The proof uses [the selection estimate on residual conflicts](Erdos917/ColumnVariation.lean) and [the resulting rectangle bound](Erdos917/ColumnScale.lean).

For fixed positive excess over $1/4$, [`ColumnElim.fourth_packing`](Erdos917/ColumnPacking.lean) requires vertex-disjoint induced matchings covering a positive fraction of all vertices. Each matching separately has more than $s$ edges. Its finite hypotheses allow $s$ of order $\sqrt n(\log n/\log\log n)^{1/4}$ with a sufficiently small constant depending on the excess. The statement allows edges between distinct matchings. The existence of such a packing remains compatible with the current necessary conditions.

### The local test for one quarter

On a set $X$, select incidences $(p,x)$ with $x\in X$ adjacent to $p$. A **fit of cost $t$** gives at most $bt$ common vectors for some $b\ge1$, on $b$ copies of each row. For each selected incidence and requested copy there is a linear combination that is the corresponding unit vector at $x$ and vanishes outside the neighborhood of $p$ in $X$. See [the definition of a fit](Erdos917/FitRows.lean).

A **private selection** is a subset $S$ in which each $x$ has a witness $p$ adjacent to $x$ and to no other member of $S$. The residual bound counts selections for which all the chosen incidences lie outside the fitted family.

- [`ColumnElim.mixed_limit`](Erdos917/ColumnLimit.lean) proves the quarter bound if, after discarding $o(n)$ vertices, a fit of cost $o(n)$ leaves a residual bound $o(\sqrt n)$.
- [`ColumnElim.local_limit`](Erdos917/ColumnLimit.lean) permits removing $o(n^2)$ edges before choosing triangles. Use a common $t=o(n)$. For each fixed $\rho>0$, all but $o(n^3)$ ordered triangles of the retained graph must admit the following choice. Take two of the three common neighborhoods of their edges. From each delete at most $t$ vertices and fit a family at cost at most $t$. For the two residual bounds $m,r$ require $(m+1)(r+1)\le\rho n$. Test the incidences in the original graph.
- [`ColumnElim.many`](Erdos917/ColumnMany.lean) gives the finite obstruction if the graph is denser than the proposed bound. [`ColumnElim.small_rectangle`](Erdos917/ColumnBudget.lean) connects the new condition with the existing triangle argument.

These are conditional results. The existence of such fits and residual bounds for general six-critical graphs is open in this development.

### Why a fit on one side suffices for the represented edges

Let $M$ be the number of distinct certified edges admitting a fitted incidence on the left. If the cost is $t$ and every private selection on the right has size at most $s$, [`ColumnElim.pairs_one_shore`](Erdos917/ColumnPairs.lean) gives, for $k\ge1$,

$$
kM \le k((k+1)t+s)n+2n^2.
$$

[`ColumnElim.isolate_copy`](Erdos917/ColumnLift.lean) uses a different linear combination for every target and copy. [`ColumnElim.private_sum`](Erdos917/ColumnPrivate.lean) bounds a full private selection by the cost of the fit plus its residual bound.

Apply this estimate in both directions. For the edges left over, both witnesses have unrepresented incidences. [`ColumnElim.second_moment`](Erdos917/ColumnRemainder.lean) charges only the product $m(1+r)$. If $m(1+r)\le\delta^2 n$ with $\delta>0$, [`ColumnElim.rectangle`](Erdos917/ColumnJoin.lean) bounds the number of edges of an available rectangle by

$$
\delta n^2+(2(k+2)t+m+r)n+4n^2/k.
$$

### The underlying linear algebra

[`ColumnElim.scalar_count`](Erdos917/ColumnLaw.lean) estimates the number of entries of a matrix that can be isolated by a row function, column-dependent linear forms on shared vectors and a witness-dependent error space. [`ColumnElim.trim`](Erdos917/ColumnTrim.lean) chooses a common restriction of each column. [`ColumnElim.add_column`](Erdos917/ColumnStep.lean) and [`ColumnElim.Display.ordered`](Erdos917/ColumnOrder.lean) bound dimension growth. Using [both orders](Erdos917/ColumnTwice.lean) leaves only private sets to count. The summation is in [`ColumnElim.cover_sum`](Erdos917/ColumnCover.lean) and [`ColumnElim.Scheme.count`](Erdos917/ColumnCount.lean). [Coordinate independence](Erdos917/ColumnUnits.lean) and [assembly](Erdos917/ColumnScalar.lean) turn separate scalar identities into a single vector argument.

For a direct graph application, put weights on each left witness set $P_i$ and let $b_i$ bound its heaviest point. Count the pairs $(i,y)$ for which the weight of the neighbors of $y$ in $P_i$ is at most half the total weight plus $b_i/2$. If this count is $D$, the right side has $|J|$ witnesses and private bound $s$, and the row set is $X$, [`ColumnElim.majority_count`](Erdos917/ColumnMajority.lean) bounds the number of certified edges by

$$
|X|s+(k+1)D+2|J||X|/k.
$$

See [the cut identity](Erdos917/ColumnCut.lean), [correction with an error space](Erdos917/ColumnCorrect.lean) and [the special case with no error](Erdos917/ColumnAligned.lean).

## Density bounds for certified rectangles

Take a bipartite graph with $a$ rows and $b$ columns. Its witnesses are $p$ row sets and $j$ column sets. A private set on one shore is a set $S$ such that every point of $S$ is the unique member of $S$ in some witness on that shore. Write $n_0,m_0$ for upper bounds on the two private-set sizes.

Mark any edges that are bridges in some rectangle formed by one witness from each shore. Each edge can use a different rectangle. All edges in that rectangle count in the bridge test, including unmarked edges. If both shores grow, $n_0=o(a)$ and $m_0=o(b)$, then any simultaneous limits of the marked fraction $\rho=|M|/(ab)$ and the two ratios $P=p/a$, $Q=j/b$ satisfy

$$
 \rho^2\le P(1-\rho)(\rho+Q),\qquad
 \rho^2\le Q(1-\rho)(\rho+P).
$$

In particular $P=Q=1$ gives $\rho\le\sqrt{1/2}$. The two shores need not have comparable sizes. This bound applies to a local system of bridge certificates. A proof of the conjecture would still need to control the graph outside such a system and to justify the required private-set bounds.

| Lean theorem | Role in the proof |
| --- | --- |
| [`ColumnElim.both_prices`](Erdos917/GradeBoth.lean) | Restricts the cuts to the marked edges and reverses them without changing the mark count. |
| [`ColumnElim.normalized_test`](Erdos917/GradeRatio.lean) | Scales the finite bound by the two shore sizes and a free parameter $g$. |
| [`ColumnElim.price_limit` and `ColumnElim.equal_ratios`](Erdos917/GradeLimit.lean) | Takes the graph limit at fixed $g$, then lets $g$ grow. This gives the first inequality and the special case $P=Q=1$. |
| [`ColumnElim.both_limits`](Erdos917/GradeDensity.lean) | Applies the limit argument to the same marked edges in both directions. |

### The finite quadratic inequality

Take integers $g\ge 1$, $U\ge 1$ and $e\ge0$ with $ab-|M|\le U$ and $e+U+4(g+1)n_0b\le ab$. Then [`ColumnElim.blank_square`](Erdos917/GradeRectangle.lean) proves

$$
 (g^2ae)^2\le
 \big(gae+g(g+1)pU\big)
 \big(g(g+1)ae+(g+1)^2a^2(j+2g^3m_0)\big).
$$

For a row with $d$ missing marks use weight $r=a\max(2U-ad,0)$. Then $rd\le U^2$ and the sum of all row weights is at least $a^2 U$. See [`ColumnElim.exposure_cost` and `ColumnElim.exposure_sum`](Erdos917/GradeRisk.lean). The weighted count of marks is bounded from below in [`ColumnElim.mass_floor`](Erdos917/GradeRows.lean). [`ColumnElim.weighted_missing`](Erdos917/GradeWeights.lean) gives an upper bound that also accepts nonconstant column weights. [`ColumnElim.blank_direction`](Erdos917/GradeDirection.lean) combines the bounds before the final choice of weights.

### Rank estimates behind the weights

For the scalar isolation identities above, let $T$ count marked entries, $D$ be the sum of column ranks restricted to marked entries, and $F$ be the sum of the witness error dimensions. Let $m_0$ bound private sets on the right. For positive integers $l,h$ put $B=(h-1)l^3(2ahm_0)+hl^2F+hlaj$. Then [`ColumnElim.graded_count`](Erdos917/GradeLaw.lean) proves

$$
 (h-1)(lT)^2\le(lD+T)\big(B+(h-1)(l+1)T\big).
$$

[`ColumnElim.make_chain`](Erdos917/GradeChain.lean) builds nested subsets of a column by minimizing rank minus a multiple of cardinality. [`ColumnElim.Display.weighted`](Erdos917/GradeLocal.lean) bounds the sum of the resulting charges at one witness. [`ColumnElim.graded_linear`](Erdos917/GradeDual.lean) permits a separate coefficient for each column.

### Individual witness prices

Use the same rectangles, now with left witnesses $P_i$, right witnesses $Q_j$ and neighborhoods $N_y$ of the columns on the row set $X$. Write $M_y\subseteq N_y$ for the marks. For each mark $(x,y)$ fix a certificate $(i,j)$.
Take nonnegative integers $r_x\le H$, $w_{yx}\le H_1$, $v_{yx}^2\le B$, $u_y$ and $z_j$. Take positive integers $l,h,k$. Require

$$
\begin{aligned}
 v_{yx}^2 &\le z_j, &
 w_{yx}+u_y^2+v_{yx}^2(l+1)&\le2u_yv_{yx}l\qquad(x\in M_y),\\
 r_x\sum_{y:x\notin N_y}u_y^2&\le D_i &&\qquad(x\in P_i).
\end{aligned}
$$

Set $T=(h-1)l^3 B(2hm_0)+hl\sum_j z_j$. [`ColumnElim.priced_bridges`](Erdos917/TollMissing.lean) proves

$$
\begin{split}
 (h-1)(k-1)\sum_y\sum_{x\in M_y}r_xw_{yx}\le{}&
 (h-1)H b(k-1)2kn_0 H_1\\
 &+k\left((h-1)l\sum_i D_i+T\sum_xr_x\right).
\end{split}
$$

The maximum entry price $B$ only appears with $m_0$. The other term uses the sum of the individual right prices.

* [`ColumnElim.toll_cover`](Erdos917/TollCover.lean) counts the entries in a fixed band by integer price thresholds. Keeping the same bands at every threshold allows one rank estimate to cover them all.
* [`ColumnElim.toll_isolate`](Erdos917/TollIsolate.lean) combines the estimates for the right witnesses with a supporting line at each entry.
* [`ColumnElim.paid_mass`](Erdos917/TollMass.lean) and [`ColumnElim.paid_sum`](Erdos917/TollCharge.lean) retain the price condition when choosing a left representative.

Here is a consequence of the finite result. Suppose both private set bounds are $o(n)$ and both shore sizes and both witness counts are $O(n)$. For uniformly bounded nonnegative real weights $r_x,u_y,z_j$, write $\Phi(u,z)=u^2-(u-\sqrt z)_+^2$. The chosen right witness for $(x,y)$ is $j(x,y)$. Then

$$
 \sum_y\sum_{x\in M_y}r_x\Phi(u_y,z_{j(x,y)})\le
 \sum_i\max_{x\in P_i}\left(r_x\sum_{y:x\notin N_y}u_y^2\right)
 +\left(\sum_xr_x\right)\sum_j z_j+o(n^2).
$$

Take an empty maximum to be zero. To obtain this deduction, approximate the weights and square roots of the prices on a fixed rational grid. Use $v_{yx}=\min(u_y,\sqrt{z_{j(x,y)}})$, omit the marks of zero value and clear denominators. Choose $l$ large enough to take equality in the bound on $w_{yx}$ at the remaining marks. Divide by $(h-1)(k-1)l$ and the scaling factors. First take the graph limit, then let $h,k,l$ grow and refine the grid. This limit deduction is given here on paper. The displayed integer bound is the Lean statement.

### Two simultaneous entry prices

The left price can also vary across marks. Keep the notation of the [individual price estimate](#individual-witness-prices) and choose natural numbers $L,d_i,a_{yx}$. At every mark require a single certificate giving both $a_{yx}\le d_i$ and $v_{yx}^2\le z_j$. The same slope, row budget and private set bounds apply. Define $E=(h-1)Hb(k-1)2kn_0 H_1$ and keep $T$ from that estimate. Then [`ColumnElim.two_prices`](Erdos917/TollSum.lean) gives

$$
\begin{split}
 (h-1)(k-1)\sum_y\sum_{x\in M_y}
     \min(L,a_{yx})r_x w_{yx}
 \le LE+k\left((h-1)l\sum_i\min(L,d_i) D_i
           + LT\sum_x r_x\right).
\end{split}
$$

At a threshold $s<L$ keep only witnesses with $d_i>s$ on the left and marks with $a_{yx}>s$. All edges of the original rectangle are still tested by the cut. [`ColumnElim.threshold_bound`](Erdos917/TollThreshold.lean) gives the estimate at each level. [`ColumnElim.price_marks`](Erdos917/TollSum.lean) sums the marks with their multiplicities, and [`ColumnElim.price_reps`](Erdos917/TollSum.lean) performs the same count on the left payments.

## Sampling two stars of representatives

Use the same marked rectangle as above. Put $a=|X|$, $b=|Y|$, $s=|J|$, and let $m$ bound the size of private sets on the right. Give each nonempty left witness $P_i$ its own probability distribution $\alpha_i$. For $N_y$ the set of rows adjacent to $y$, define

$$
\begin{aligned}
 U_t&=\sum_{i,y}(1-\alpha_i(N_y))^t,\\
 V&=\sum_{i,j}\Pr_{u,v\sim\alpha_i}
       [\,Q_j\text{ contains no common neighbor of }u,v\,],\\
 L&=\sum_{i,x}\alpha_i(x)^2 .
\end{aligned}
$$

The two draws in $V$ are independent. [`ColumnElim.two_stars`](Erdos917/RouteSampling.lean) proves for all positive integers $k,t$ that the number $T$ of marks satisfies

$$
 kT\le kam+2as+(k+1)\bigl(2kU_t+4tV+kb(t+1)^2L\bigr).
$$

Each star has a center and $t$ leaves in $P_i$. Use a star avoiding the target row. A leaf and its center agree on the side of a bridge cut if a column in $Q_j$ is adjacent to both. Thus each failure of this common-neighbor test costs at most one dimension. If the two stars intersect, charge all columns for that left witness. This gives the term involving $L$.

| Lean theorem | Role |
| --- | --- |
| [`ColumnElim.Cut.routes`](Erdos917/RoutePlan.lean) | Writes a column value using a fixed value and differences along links between representatives. |
| [`ColumnElim.route_count` and `ColumnElim.route_square`](Erdos917/RouteCount.lean) | Bounds the marks using the number of uncovered columns and failed links. |
| [`ColumnElim.Stars.count`](Erdos917/RouteFail.lean) | Gives a deterministic version with prescribed stars. |
| [`ColumnElim.Law.choose_pair`](Erdos917/RouteRepeat.lean) | Chooses two stars by averaging the joint cost of coverage, link failures and repetitions. |

### What this adds to the quarter bound

[`ColumnElim.many_barriers`](Erdos917/RouteLimit.lean) is a necessary condition on any sequence exceeding $1/4$ by a fixed positive amount. A positive fraction of all ordered vertex triples must be triangles whose **three** corners satisfy [ColumnElim.Barrier](Erdos917/RouteBarrier.lean). At each corner the two sets are the common neighborhoods on the two incident edges.

The earlier joint test using rank and residual private sets must fail on these sets. Moreover, after any permitted deletions on both sides there must remain disjoint subsets forming a dense rectangle in which all edges have bridge certificates. This rectangle must fail [the two-star test](Erdos917/RouteGraph.lean) in both orientations, for every permitted $k$, sample size and choice of distributions. The theorem specifies the constants and permits a spanning subgraph for counting density.

[`ColumnElim.star_limit`](Erdos917/RouteLimit.lean) gives the upper coefficient $1/4$ if the number of such triples is $o(n^3)$ for every fixed pair of positive thresholds, with a common $o(n)$ deletion budget and $o(n^2)$ lost edges. The required scarcity of these triples remains open in this development.

## High minimum degree subsets

The following results concern a six-chromatic graph $G$ on $n$ vertices in which deleting any edge allows a five-coloring. Write $\mu$ for an upper bound on its induced matching number. There is no criticality or coloring assumption on the subset $S$.

**A size bound.** For each $\eta>0$, [`Region.strict_79`](Erdos917/RegionStrict.lean) gives $\gamma>0$ and $N$ such that if $n\ge N$ and $\mu\le\gamma n$, then every $S$ of minimum internal degree at least $(1/2+\eta)|S|$ satisfies
$$
 |S| < \left(\frac{79}{100}-c_\eta\right)n,\qquad
 c_\eta=\frac1{20}\min\left\{\frac1{10},\frac{(\eta/2)^2}{26843545600}\right\}.
$$
The constants are conservative. The matching hypothesis is essential to the current proof. The conclusion does not give a quarter bound on the edge count of the host.

**A vertex deletion theorem.** For each $\eta,\zeta>0$, [`Region.trim_critical`](Erdos917/RegionCritical.lean) gives a sufficiently small $\gamma>0$ and a sufficiently large $N$ with the same uniformity. There is $W\subseteq S$ with $|S\setminus W|\le\zeta n$, a proper three-coloring of $G[W]$ and minimum internal degree at least $(1/2+\eta/2)|W|$. In particular the vertex loss is $o(n)$ for $\mu=o(n)$ and fixed $\eta$.

For an explicit version, choose $0<a\le1/100$ and $\delta=a^{20}/16384$. If $\delta n\ge1$, $30\mu\le\delta^4 n$ and the minimum internal degree in $S$ is at least $|S|/2+80an$, [`Region.quantitative_trim`](Erdos917/RegionCritical.lean) gives a three-colorable $G[W]$ at cost at most $3a^2 n$ vertices. The proof works with the original graph. In particular none of the edges of the final induced subgraph are discarded.

### From individual colorings to simultaneous tests

[`Region.Deep.twins`](Erdos917/RegionTwin.lean) bounds the edges at a fixed vertex for which the same pair of principal colors can occur at both ends. Every such edge supplies many adjacent pairs of principal neighbors. For a fixed pair, the possible other endpoints of the edge lie in a triple intersection of size at most the allowance for rare colors.

After choosing one deletion coloring for each ordered edge, count triples $(x,z,t)$ where edge $xt$ has no suitable coloring or the chosen coloring fails at $z$. [`Region.Book.volume_bound`](Erdos917/RegionBook.lean) controls this count using the ordered exceptional pairs from [`Profile.matching_exceptions`](Erdos917/ProfileRare.lean). Declare $x,z$ compatible if both orders have at most $b$ failed tests in the $t$ coordinate. [`Region.make_zone`](Erdos917/RegionFinite.lean) discards at most $b$ vertices to obtain $U$. Each remaining point has at most $b$ incompatible partners. For any fixed $x\in U$ and any compatible set of test points, only a controlled number of $t$ fail a simultaneous test.

### Why a spindle matters

For every successful edge $xt$, [`Region.Works.local_three`](Erdos917/RegionUnion.lean) recolors both endpoints and gives a proper three-coloring on the tested vertices in the union of their neighborhoods. In a Moser spindle give the shared vertex of the two diamonds weight two, and the other six labels weight one each. [`Region.Local.load`](Erdos917/RegionLoad.lean) bounds the total weight seen by each successful extra vertex by four. Summing over that vertex contradicts the minimum degree bound when the seven labels are pairwise compatible. This is [`Region.Zone.no_spindle`](Erdos917/RegionSpindle.lean).

Let $A\subset U$ be a largest set with maximum internal degree at most $2d$, and put $T=U\setminus A$. [`Region.Cut.maximal`](Erdos917/RegionMaximal.lean) shows that every point of $T$ sees more than $2d$ vertices of $A$. Each compatible edge of $T$ in a compatible triangle with a point of $A$ has at most $3b$ common neighbors in $T$. Otherwise one could complete a spindle. See [`Region.Cut.no_dual`](Erdos917/RegionDual.lean).

### Recovering the original edges and excluding odd walks

For each $i\in T$ let $L_i$ consist of its neighbors in $T$ that have at most $3b$ common neighbors with $i$ in $T$. [`Region.Cut.light_floor`](Erdos917/RegionLight.lean) gives a lower bound on $|L_i|$. For most ordered edges $ij$, the intersection $L_i\cap N_T(j)$ is small. On a triangle $ijk$, comparing $N_T(i),L_j,L_k$ in all three orders gives [`Region.Cut.no_three`](Erdos917/RegionTriple.lean). The resulting bound on common neighbors is first proved for [regular pairs](Erdos917/RegionSmooth.lean).

A second application of the coloring tests proves [independence of the entire set $A$](Erdos917/RegionTarget.lean) and bounds common neighbors on [every original edge](Erdos917/RegionRecover.lean) of the remaining $T'\subseteq T$. A shortest odd closed walk of length $\ell\ge5$ has at most two positions adjacent to any given vertex of $T'$ by [`Region.Shortest.visits`](Erdos917/RegionOdd.lean). Each point of $A$ compatible with the entire walk must miss at least two positions by [`Region.Cut.misses`](Erdos917/RegionCircuitTest.lean). [`Region.Cut.binary`](Erdos917/RegionBalance.lean) rules out both triangles and longer odd walks by degree counting. This proves [`Region.Zone.trim`](Erdos917/RegionThree.lean).

### The strict size estimate

Applying the tripartite result below gives [`Region.region_79`](Erdos917/RegionFraction.lean) with any positive additive error in the vertex fraction. For a strict saving, [`Profile.drop_positive`](Erdos917/ProfileShift.lean) prices a small decrease in both witness bounds. [`Profile.Parts.buy`](Erdos917/ProfileAllowance.lean) fits that cost into the error budget and [`Profile.tuned_gap`](Erdos917/ProfileMargin79.lean) improves the tripartite bound. The vertex loss in the reduction is chosen smaller than the resulting saving.

## A conditional size bound for a tripartite core

[`Profile.tripartite_79`](Erdos917/ProfileTripartite.lean) proves the following statement in the original graph. For every $\eta>0$ there exist $\gamma>0$ and $N$ such that if

* $G$ has $n\ge N$ vertices, is six-chromatic and becomes five-colorable on deleting any edge,
* every induced matching in $G$ has size at most $\gamma n$,
* $G[S]$ is three-colorable and has minimum degree at least $(1/2+\eta)|S|$,

then $100|S|<79n$. The constants work for **all** qualifying subsets simultaneously. In particular, the bound applies eventually in a sequence whose induced matching number is $o(n)$. It concerns the order of a subset. There is no assumption of criticality for $G[S]$.

### From an arbitrary three-coloring to normalized deletions

[`Profile.Three.divide`](Erdos917/ProfileSort.lean) orders the color classes $A,B,C$ by size. Let $O=V(G)\setminus S$ and $a=|A|$. [`Profile.Division.parts`](Erdos917/ProfileNormalize.lean) derives $|B|=(1+q-\theta)a$, $|C|=(q+\theta)a$ and $0<\eta\le q\le\theta\le1/2$. Each core vertex has more than $(1+q)a+r$ neighbors in $S$ for the error allowance $r$ chosen below, when $100|S|\ge79n$.

| Lean theorem | Role |
| --- | --- |
| [`Profile.matching_exceptions`](Erdos917/ProfileRare.lean) | Bounds the number of ordered edges exhibiting a deletion coloring with three frequent nonconflict colors at the first endpoint. |
| [`Profile.Parts.common_edge`](Erdos917/ProfilePair.lean) | Any two vertices in $A$ still have an edge in their common neighborhood after the rare colors of the first vertex have been excluded. |
| [`Profile.Parts.orient`](Erdos917/ProfileRename.lean) | The two pairs of frequent colors meet in one color. Renames the colors using this intersection. |
| [`Profile.Parts.regular_view`](Erdos917/ProfileTypical.lean) | Supplies the required normalized coloring for every edge whose two orientations pass the frequency test. |
| [`Profile.missed_orientations`](Erdos917/ProfileRetain.lean) | Bounds the number of omitted edges by twice the count of exceptional ordered pairs. |
| [`Profile.numeric_79`](Erdos917/ProfileAutomatic.lean) | Proves the finite bound using only the numerical error budget, degree conditions, part sizes, criticality and matching bound. |
| [`Profile.parameters`](Erdos917/ProfileTune.lean) | Chooses a matching threshold, a lower bound on the graph order and the remaining parameters uniformly from $\eta$. |

### The finite statement using specified deletion colorings

The intermediate theorem [`Profile.whole_79`](Erdos917/ProfileCritical.lean) also accepts independently supplied colorings and error bounds. Take an upper bound $\mu$ on the induced matching size and a positive integer $g$. The integer $r$ above is also the tolerance for color exceptions.

Use $(I,J,\beta)=(B,C,\theta)$ and $(C,B,1-\theta)$ in turn. Let $d_A(y)$ count neighbors in $A$ and $r_y=1-d_A(y)/a$. Use all columns $y\in B$ in the first direction, and the columns $y\in C$ with $r_y\le\theta$ in the second.

For each direction [Profile.Typical](Erdos917/ProfileData.lean) allows a set of omitted edges in the $A,I$ rectangle. Each retained edge $xy$ in a selected column must have a [Profile.View](Erdos917/ProfileColors.lean). In a five-coloring after deleting $xy$, both endpoints have color 4 and all vertices in $A$ avoid colors 1 and 2. There are at most $r$ exceptions to **each** of the following rules.

* Neighbors of $y$ in $A$ have color 0.
* Neighbors of $x$ in $I$ have color 1 or 2.
* Neighbors of $y$ in $J$ have color 2.

Let $L$ be [Profile.lossAt](Erdos917/ProfileTest.lean) for the retained edges in this direction. It includes twice the number of omitted edges, as well as the finite error in the rectangle bound. With $K=6\,710\,886\,400$, the required tolerances are $KL\le a^2q$ and $K(|J|L+2|I|ar)\le a^3q^2$. These hypotheses are part of the theorem.

### How the size bound follows

| Lean theorem | Role |
| --- | --- |
| [`Profile.View.center_cut`](Erdos917/ProfileCuts.lean) | For a center in $J$ with color 2, certifies bridges on the neighboring selected columns. The witness sets lie in $O$ and $J\cup O$. |
| [`Profile.View.large_cut`](Erdos917/ProfileCuts.lean) | If $q+r_y>\beta$, both witnesses can be taken in $O$. |
| [`Profile.Palette.summed_loss`](Erdos917/ProfileTally.lean) | Accounts for the same missing mark at different centers. |
| [`Profile.Parts.shore`](Erdos917/ProfileData.lean) | Supplies both families of tests from the degree and coloring hypotheses. |
| [`Profile.two_shores`](Erdos917/ProfileCore.lean) | Combines the weighted rectangle estimates with the degree sum on $A$. |
| [`Profile.size_79`](Erdos917/Profile79.lean) | Uses 111 parameter regions with rational certificates. Under the contrary size assumption, the two lower bounds for the total normalized deficit exceed the available budget. |

### Two degree bounds for the same bridge

Here the minimum degree and the error allowance are explicit hypotheses. Take a six-chromatic graph in which every edge deletion permits a five-coloring. Take disjoint independent sets $A,B,C$ and let $O$ be their complement. Write

$$
 a=|A|>0,\qquad |B|=a(1+q-\beta),\qquad |C|=a(q+\beta),
 \qquad 0<q\le\beta,\quad q+\beta\le1.
$$

Assume every vertex in $A\cup B\cup C$ has more than $a(1+q)+r$ neighbors in that union. Let $k,r$ be natural numbers with $5k+1\le r$. Fix $xy\in E(G)$ with $x\in A$, $y\in B$. Require both ordered pairs $(x,y),(y,x)$ to pass the [frequency test](Erdos917/Pinning.lean) at $k$, meaning neither satisfies the exceptional predicate with the original adjacency relation.

Write $M$ for the number of missing pairs between $B$ and $C$. For a part $D$ put $d_D(v)=|N(v)\cap D|$, $m_D(v)=|D|-d_D(v)$ and $s_D=aq-m_D(x)$. Choose $q\le\theta\le\min(\beta,1-\beta)$. Assume

$$
 m_A(y)\le a\theta,\qquad
 M\le a^2q\theta + a(\beta-\theta)s_B+a(1-\beta-\theta)s_C.
$$

[`Profile.Parts.priced_local`](Erdos917/ProfilePriced.lean) gives two vertices $u,v\in O$ with

$$
 d_A(u)\le m_A(y)+r,\qquad d_B(v)\le m_B(x)+r,
$$

such that $xy$ is a bridge between $N(u)\cap A$ and $N(v)\cap B$. Both bounds apply to the same certificate. When $\beta=\theta\le1/2$ and $M\le a^2q\theta$, [`Profile.Parts.priced_all`](Erdos917/ProfilePriced.lean) applies to every edge between $A$ and $B$ passing the two tests.

The key count uses the normalized deletion colors of [the view](Erdos917/ProfileColors.lean). In Lean the conflict color is 4 and the principal pairs are $\{1,2\}$ at $x$ and $\{0,2\}$ at $y$. If color 2 occurs anywhere in $B$, both colors 1 and 2 must occupy more than $s_D$ vertices of each $D=B,C$. The equal-color pairs are missing. Counting them with a single allowance of $r$ forces the strict reverse of the displayed bound on $M$.

| Lean theorem | Contribution |
| --- | --- |
| [`Profile.View.shade_cost`](Erdos917/ProfileBlocks.lean) | Counts disjoint sets of missing pairs of each color. |
| [`Profile.Tints.total_loss`](Erdos917/ProfileTintLoss.lean) | Charges exceptional neighbors once across both parts. |
| [`Profile.View.both_shades`](Erdos917/ProfileClearance.lean) | Gives the four lower bounds on the color classes. |
| [`Profile.View.split_floor`](Erdos917/ProfileSplit.lean) | Gives the strict lower bound on $M$ if color 2 occurs in $B$. |
| [`Profile.View.priced`](Erdos917/ProfilePriced.lean) | Locates both witnesses and verifies their degree bounds and the cut. |

The result is local. No induced matching bound is needed once the two frequency tests hold. There is no claim that every core satisfies the missing pair hypothesis.

### From missing degrees to total payments

Take integer thresholds $\alpha,\beta'$ on $A,B$ and define

$$
 \begin{aligned}
 c_D(u,\lambda)&=\mathbf{1}_{d_D(u)>0}(\lambda-d_D(u))_+,\\
 F_D(\lambda)&=\sum_{u\in O}c_D(u,\lambda),\\
 R_D(x,\lambda)&=(\lambda-m_D(x)-r)_+.
 \end{aligned}
$$

In the preceding bridge theorem, $u$ pays at least $R_A(y,\alpha)$ and $v$ pays at least $R_B(x,\beta')$. This includes the requirement that a charged external vertex has an actual neighbor on the indicated shore. See [`Profile.Priced.charges`](Erdos917/ProfileContact.lean).

[`Profile.fund_bound`](Erdos917/ProfileFund.lean) applies the [two-price inequality](#two-simultaneous-entry-prices) to any family of marked edges with such certificates. In its notation use $L=\alpha$, $a_{yx}=R_A(y,\alpha)$, $v_{yx}^2\le \sigma R_B(x,\beta')$ for an integer scale $\sigma$, and a common representative budget $D$. The two payment terms become $D F_A(\alpha)$ and $\sigma F_B(\beta')$. An induced matching bound $\mu$ supplies both private set bounds $30\mu$.

Under the global missing pair hypothesis with $\beta=\theta$, [`Profile.Parts.fund_regular`](Erdos917/ProfileBothPrices.lean) gives this estimate directly on every retained edge between $A$ and $B$. The graph assumptions now supply all certificates. [`Profile.Parts.reverse_price`](Erdos917/ProfileBothPrices.lean) lets the same count be used with the shores exchanged. A global upper bound on the available payments is a separate requirement.

## Common neighbors and smaller rectangles

Use the graph assumptions and the retained edges of [the bridge theorem](#two-degree-bounds-for-the-same-bridge). Let $m_D(z)=|D|-d_D(z)$. Here we replace the upper bound on missing pairs between $B$ and $C$.

* For $\beta=\theta\le1/2$, [`Profile.Parts.retained_linked`](Erdos917/ProfileCommon.lean) uses $|N_C(y)\cap N_C(z)|>r$ for every $y,z\in B$. [`Profile.Parts.retained_close`](Erdos917/ProfileCommon.lean) derives the same certificate from $|A|\le |B|+r$.
* More generally choose $W\subseteq B$. Suppose a retained edge $xy$ with $y\in W$ satisfies $m_A(y)\le a\theta$ and $m_B(x)+d\le aq$, where $a=|A|$ and $\theta\le\min(\beta,1-\beta)$. Suppose $y$ shares more than $r$ neighbors in $C$ with every vertex in $W$ and with all but at most $d$ vertices in $B$. [`Profile.Parts.selective`](Erdos917/ProfileSelective.lean) gives a bridge between the two witness traces on $A,W$ with
  $$
       d_A(u)\le m_A(y)+r,\qquad d_B(v)\le m_B(x)+r+d .
  $$
  Both witnesses lie in $O$. The second bound includes all neighbors in $B$.
* [`Profile.subrect_bound`](Erdos917/ProfileSubrect.lean) adds the two payments for marked edges on smaller shores $U\subseteq A$ and $W\subseteq B$. It uses full contact payments on $A,B$ and allows different error allowances on the two sides. [`Profile.Subrect.reverse`](Erdos917/ProfileSubrect.lean) reverses the certificate.

For integer $h$ write $T(h)=|\{y\in B:m_C(y)>h\}|$. Take $h\le g$ with $h+g+r<|C|$. The choice $W=\{y\in B:m_C(y)\le h\}$ works with $d=T(g)$ in [`Profile.Parts.tail_price`](Erdos917/ProfileTails.lean). Its size is $|B|-T(h)$.

The missing pair count $M_{BC}$ equals $\sum_{j=0}^{|C|-1}T(j)$ by [`Profile.tail_sum`](Erdos917/ProfileTails.lean). For integers $s\ge0$, $l>0$ and $2(s+l)+r\le |C|$, [`Profile.tail_pair`](Erdos917/ProfileAverage.lean) supplies thresholds $s\le h\le g$ with $h+g+r<|C|$ and

$$
            sT(s)+l\big(T(h)+T(g)\big)\le M_{BC}.
$$

These are finite bounds. Further estimates on the payments are needed to deduce an upper edge density.

## Payment for a contact in the largest part

[`Profile.all_cores`](Erdos917/ProfileAllCores.lean) is a finite statement for an edge-critical six-chromatic graph of order $n$ with induced matching number at most $\mu$. Choose $0<\eta\le1$ with

$$
          \eta^4 n\ge 1024,\qquad 30\mu\le(\eta^4/1024)^4 n .
$$

It gives one set $R$ of size at least $(1-\eta)n$ before any core is chosen. Take a core as in [the bridge theorem](#two-degree-bounds-for-the-same-bridge), entirely in $R$, with the two larger parts first, $\beta=\theta\le1/2$, and a degree margin $r\ge\eta n$. Put $a=|A|$, $b=|B|=a(1+q-\theta)$, $c=|C|=a(q+\theta)$, and

$$
        M^+=M_{BC}+2r(b+c),\qquad
        D_p=\big(a(1+q)-d_A(p)-d_B(p)-d_C(p)\big)_+ .
$$

For $p\in R$ touching $A$ set $v=d_B(p)$ and $w=d_C(p)$. If $v+w>b$, then $v,w>aq$ and

$$
             M^+\ge a^2q+(v-aq)(w-aq).
$$

Use the test supplied by $R$, [`Profile.Tested.guarded`](Erdos917/ProfileExpense.lean), [`Profile.Guard.above_B`](Erdos917/ProfileNeighbors.lean) on the two shores, and [`Profile.Guard.path_floor`](Erdos917/ProfilePathCost.lean). The argument first rules out edges between $N_B(p)$ and $N_C(p)$, even when $p$ has just one neighbor in $A$. It counts paths of length three starting in one of these sets and ending at a fixed neighbor of the other set. [`Profile.Guard.sparse_start`](Erdos917/ProfileReach.lean) selects a start for each direction. [`Profile.corner_floor`](Erdos917/ProfileCorners.lean) counts the missing pairs without charging any pair twice.

In particular $M^+\le a^2q$ implies $v+w\le b$. For every integer $0\le\alpha\le a\theta$, [`Profile.AllCores.total_full`](Erdos917/ProfileAllCores.lean) then gives

$$
 \sum_{p\in O}\mathbf 1_{d_A(p)>0}\,(\alpha-d_A(p))_+
 \ \le\ \sum_{p\in O} D_p+\eta n\alpha .
$$

[`Profile.AllCores.total`](Erdos917/ProfileAllCores.lean) also permits $M^+>a^2q$ when $\alpha\le aq$ or when

$$
         M^+\le a^2q + a(1-\theta-q)(a\theta-\alpha).
$$

This bounds the total payment on the first list. Combining several lists requires additional estimates.

## Simultaneous payments in three parts

Keep the notation of [the preceding theorem](#payment-for-a-contact-in-the-largest-part), with $a=|A|$, $b=|B|$, $c=|C|$. For $y\in B$ and $z\in C$, count the edges between $N_B(z)$ and $N_C(y)$. These count the walks of length three from $y$ to $z$ alternating between the two parts. Repetitions are allowed. Choose $U\subseteq B$ such that this count is greater than $r(b+c)$ for every $y\in U,z\in C$. Choose $W\subseteq C$ by reversing the parts. The two requirements hold separately even when one selected set is empty.

For a set $I$ and a subset $J$ define
$$
 P(I,J,h)=\sum_{p\in O\colon N_J(p)\ne\varnothing}(h-d_I(p))_+.
$$
The [selected contact definition](Erdos917/ProfileSelectedFund.lean) tests membership in $J$ and charges the degree into the whole of $I$. In particular, shrinking $J$ can only decrease this sum. [`Profile.selected_bound`](Erdos917/ProfileSelectedBound.lean) gives the same inequality as the earlier two-price estimate with each fund replaced by the corresponding $P(I,J,h)$, where $J$ is the set of vertices of that part used in the rectangle.

Take integer thresholds $\alpha,\kappa,\nu\ge0$. Use the previous affordability test for $\alpha$, and assume $\kappa+r,\nu+r\le aq$. Choose $1\le\Omega\le2$ satisfying at least one of
$$
  2aq\le a-\alpha,\qquad
  2(\alpha+aq)\le \Omega a(1+\theta-q).
$$
Then [`Profile.AllCores.funds`](Erdos917/ProfileThreeFunds.lean) proves
$$
 P(A,A,\alpha)+P(B,U,\kappa)+P(C,W,\nu)
 \le \Omega\sum_{p\in O}D_p+\eta n(\alpha+\kappa+\nu).
$$
In particular, if $2q+\theta\le1$ and $M^+\le a^2q$, the coefficient can be one for the whole range $\alpha\le a\theta$. The exceptional set is the same for every allowed choice of the parts, subsets and thresholds.

| Declaration | Content |
|---|---|
| [`Profile.Probe.pair_columns`](Erdos917/ProfileTouch.lean) | A common neighborhood bound obtained by testing four fixed vertices. |
| [`Profile.Probe.opposite`](Erdos917/ProfileBroad.lean) | A path count also controls the intersection in $A$ at the $C$ endpoint with parameter $\theta$. |
| [`Profile.Probe.no_pair`](Erdos917/ProfileNoTriangle.lean) | If $p$ touches $A$ and has an adjacent pair of neighbors in $B,C$, then $d_B(p)+d_C(p)\le2aq$. |
| [`Profile.Probe.caps`](Erdos917/ProfilePopular.lean) | One sufficiently large path count between two contacts bounds $d_A(p)$ and two sums of degrees. |
| [`Profile.Parts.scope_eligible`](Erdos917/ProfilePathTails.lean) | The missing degree tails give a sufficient condition for $U$ or $W$. |
| [`Profile.Tested.simultaneous`](Erdos917/ProfileSimultaneous.lean) | At thresholds $\kappa,\nu\le aq$, the three prices at a tested point sum to at most $\Omega D_p+r$. |
| [`Profile.Tested.reserved`](Erdos917/ProfileReserved.lean) | Reserving $r$ at each smaller part removes the additive error at every tested point. |
| [`Profile.AllCores.unit_funds`](Erdos917/ProfileThreeFunds.lean) | The stated special case for the total payments. |

This estimate leaves open whether enough marked edges admit certificates on such subsets. The induced matching condition remains in effect.

## Fixed subsets for all ordinary deletions

Use the three sets and degree margins of [the preceding theorem](#payment-for-a-contact-in-the-largest-part). Write $t=a\theta$, $g=a(1-\theta)$ and $M=M_{BC}$. The next assertion needs just the degree hypotheses and criticality. It applies to each normalized deletion individually. No upper bound on the induced matching number is required once these colorings are available.

Suppose $2M<gt$. [`Profile.Parts.pools`](Erdos917/ProfilePoolDegree.lean) gives two subsets $P\subseteq B$ and $Q\subseteq C$ with sizes $p,z$. Their [bounds](Erdos917/ProfilePoolMass.lean) include
$$
 pt\le M,\qquad zg\le M,\qquad pt+zg-2pz\le M.
$$
Every vertex in $B\setminus P$ has more than $aq$ neighbors in $C\setminus Q$ and conversely. Both sets are chosen before the target edge or the coloring. The orientation may still vary on the exceptional sets.

| Declaration | Result |
|---|---|
| [`Profile.Parts.minority`](Erdos917/ProfileMinority.lean) | Uses the two full principal color classes on each shore to bound the minority in $B$ and the class with the other color in $C$. |
| [`Profile.pooled`](Erdos917/ProfileFringe.lean) | Taking unions preserves the degree restrictions into the opposite complements. |
| [`Profile.Pools.bounds`](Erdos917/ProfilePoolDegree.lean) | Gives the three size bounds simultaneously. |
| [`Profile.Pools.dichotomy`](Erdos917/ProfilePoolColors.lean) | In every normalized deletion from $A$ to $B\cup C$, the two complements avoid opposite principal colors. |
| [`Profile.Pools.anchors`](Erdos917/ProfileAnchors.lean) | The column fixes the order of the two colors when it belongs to one of the complements. |
| [`Profile.Anchors.contact_cap`](Erdos917/ProfileAnchorCaps.lean) | A tested point touching $A$ and one complement has at most $aq$ neighbors in the other complement. |
| [`Profile.Anchors.first_cap`](Erdos917/ProfileAnchorCaps.lean) | For a tested point touching both complements, the two missing degrees at the contacts bound its degree in $A$, up to $r$. |

The last two results use the fixed point tests from the uniform core theorem. They count actual contacts, including a single edge. The hypotheses permit different orientations in parts of the neighborhood that were excluded.

## A frequency cutoff for reversed colors

Keep the two fixed subsets $X\subseteq B$ and $Y\subseteq C$ above, interchanging the names of the smaller parts if necessary. Use a column set $W\subseteq X$. Let $T\subseteq A\times W$ be a set of target edges with normalized deletion colorings $F_e$. Give them nonnegative weights $\omega_e$ of total at most one per row. Each retained vertex may fail the principal color tests on targets of total weight at most $\delta$. Each $w\in W$ misses at most $\ell$ neighbors in $A$.

Choose $B\subseteq D\subseteq X\cup U$. The frequency at $v\in U$ is the sum of the weights for which $v$ sees the row endpoint and has color 2 in the Lean numbering. There exists a set $K\subseteq U$ with frequencies at least $\ell+2\delta+\lvert K\rvert$ on $K$ and less than $\ell+2\delta+\lvert K\rvert+1$ elsewhere in $U$. The additive one accounts for rounding. Put $D'=D\setminus K$ and let $R_e$ count the vertices of $U\setminus K$ contributing to the frequency on target $e=(x,w)$.

| Declaration | What Lean proves |
|---|---|
| [`Profile.stable_columns`](Erdos917/ProfileVoteRows.lean) | Bounded column weights turn the count of failed vertex tests into a weighted bound. |
| [`Profile.frequency_cut`](Erdos917/ProfileFrequency.lean) | The set $K$ exists for any frequencies, including ties. |
| [`Profile.FrequencyCut.weighted`](Erdos917/ProfileBallots.lean) | $4\sum_{e\in T}\omega_e R_e\le (\lvert U\rvert+\ell+2\delta+1)^2$. |
| [`Profile.Ballots.paid_cut`](Erdos917/ProfileHighVotes.lean) | A retained vertex touching both $W$ and $K$ misses at least $\lvert K\rvert$ neighbors in $A$, provided $W$ is retained. |
| [`Profile.Ballots.internal`](Erdos917/ProfileVoteLoss.lean) | A retained vertex in $C$ touching $W$ has more than $a q+r$ neighbors in $D'$ under the degree margins above. |
| [`Profile.Ballots.mark`](Erdos917/ProfileVoteCharge.lean) | A positive request gives two external witnesses and a cut certifying the target bridge, with a separate degree bound on each witness. |
| [`Profile.variable_bound`](Erdos917/ProfileVoteBound.lean) | The rectangle estimate using selected contacts allows a different second margin on each marked target. |

For an integer threshold $\nu$, the request is $J_e=(\nu-r-m_{D'}(x)-R_e)_+$, where $m_{D'}(x)$ counts the missing neighbors in $D'$. With $M_{AD'}$ counting the missing pairs, [`Profile.Ballots.total_request`](Erdos917/ProfileVoteCharge.lean) gives
$$
\sum_{e\in T}\omega_e J_e
\ge (\nu-r)\sum_{e\in T}\omega_e
  - M_{AD'}-\frac{(\lvert U\rvert+\ell+2\delta+1)^2}{4}.
$$
The bridge assertion uses $\nu\le aq+r$, edge criticality, the three degree margins, retention of $W$ and $C$, and the visibility condition $m_A(w)\le a\min(\beta,1-\beta)$, where $\lvert C\rvert=a(q+\beta)$. The rectangle estimate additionally uses an induced matching bound and $W\subseteq D'$. These are finite implications. The estimates alone do not establish the quarter bound.

## Choosing exceptional rows at each column

Keep the same rectangle, degree margins, color tests and visibility hypotheses. Let $a=\lvert A\rvert$ and $l=\lvert U\rvert$. Assume $\omega_{xw}\le\phi(w)$ with $\phi$ nonnegative and $\sum_{w\in W}\phi(w)\le1$. Two choices of the omitted set give sharper estimates. They do not need a common bound $\ell$ in the reversal error.

First, call a row heavy for $v$ if the total weight of its reversals at $v$ is at least $\eta>0$. For each $w$, count the heavy rows adjacent to $w$ when computing the frequency of $v$. Choose the cutoff using those counts. With the corresponding omitted set at $w$, the remaining reversals satisfy

$$
 \sum_{e\in T}\omega_e R_e\le la\eta+(l+2\delta/\eta+1)^2/4.
$$

| Declaration | What Lean proves |
|---|---|
| [`Profile.Ballots.joint_loss`](Erdos917/ProfileColumnCost.lean) | If a retained $p$ sees $v,w$ and $w$ is retained, at most $2\delta/\eta$ rows heavy for $v$ see both $p,w$. |
| [`Profile.Ballots.column_cutoff`](Erdos917/ProfileColumnPay.lean) | Simultaneous bounds on the total request and the largest charge at each retained witness. |
| [`Profile.Ballots.column_mark`](Erdos917/ProfileColumnBridge.lean) | Positive requests certify the corresponding marked entries. |
| [`Profile.column_bound`](Erdos917/ProfileColumnFund.lean) | The weighted rectangle bound charges each right witness once across all contacted columns. |

The second method selects a set $J_w\subseteq A$ for each $w$. Let $K_w$ consist of the vertices in $U$ adjacent to at least one retained neighbor of $w$ whose missing rows all lie in $J_w$. Maximize $d_w=\lvert K_w\rvert-\lvert J_w\rvert$ over $J_w$. Off $J_w$ omit $U\setminus K_w$. On $J_w$ omit all of $U$ and lower $\nu$ by $d_w$, truncating at zero. With $c=\min(\nu,l/2)$, the resulting requests satisfy

$$
 \sum_{e\in T}\omega_e J_e\ge
   (\nu-r)\sum_{e\in T}\omega_e-M_{AD}-l(a\eta+2\delta/\eta)-c(l-c).
$$

The term $c(l-c)$ equals $l^2/4$ when $l\le 2\nu$. For $l>2\nu$ the saving is $(l/2-\nu)^2$.

| Declaration | What Lean proves |
|---|---|
| [`Profile.ContactCut.remaining`](Erdos917/ProfileContactCut.lean) | Each retained neighbor of $w$ misses at least as many rows as it has neighbors in $U\setminus K_w$. |
| [`Profile.ContactPlan.restore`](Erdos917/ProfileContactPlan.lean) | On any entry, the missing rows and the discount cover the omitted neighbors. |
| [`Profile.Ballots.plan_reversals`](Erdos917/ProfileContactTotal.lean) | The reversals still counted outside $J_w$ cost at most $l(a\eta+2\delta/\eta)$. |
| [`Profile.ContactPlan.total`](Erdos917/ProfileContactCost.lean) | The total weighted discount, truncated at $\nu$, is at most $c(l-c)$. |
| [`Profile.Ballots.plan_total`](Erdos917/ProfileContactRequest.lean) | The displayed lower bound on total requests. |
| [`Profile.Ballots.plan_mark`](Erdos917/ProfileContactMark.lean) | A positive discounted request gives an external bridge certificate. |
| [`Profile.plan_bound`](Erdos917/ProfileContactBound.lean) | One right charge per witness suffices when $W\subseteq D\setminus U$. |

## Affine weights for variable requests

The following finite real inequality is conditional on a weighted price test. Take a probability distribution on the rows. For nonnegative missing degrees $t_x$ and errors $e_x$, suppose $\mathbb E t_x\le m$, $\mathbb E e_x\le E$, $0<m\le\min(H,q)$, and $g_x+H e_x\ge(H-t_x)_+(q-t_x)_+$. The [entry estimate](Erdos917/ProfileRowEntry.lean) gives such a lower bound on the sum of the weighted requests in a row.

For $k>0$ put $b=(1+k)^2/(4k)$ and $L=((H-m)(q-m)-(1+k)HE)_+$. Use nonnegative costs $X,Y$, a scale $\alpha\ge0$ and slack $z\ge0$. Suppose for all $s\in[0,1]$ and all weights $0\le v_x\le1+k$ with $v_xt_x\le bm$ that

$$
 \alpha(2s-s^2)\mathbb E(v_xg_x)
 \le bmqX+z+\alpha s^2Y\mathbb E v_x.
$$

Then [`Profile.WeightedRowTest.product`](Erdos917/ProfileRowOpt.lean) gives
$\alpha L^2\le(bmqX+z)(Y+L)$.
The proof uses the [truncated affine weights](Erdos917/ProfileRowSlope.lean) $v_x=(1+k-kt_x/m)_+$ and [their average](Erdos917/ProfileRowAverage.lean). At $k=1$ and $X+Y\le B$, [`Profile.WeightedRowTest.expense`](Erdos917/ProfileRowEntry.lean) gives $4\alpha L^2\le mq(B+L)^2+4z(B+L)$. The hypotheses of the real test still have to be justified in each graph application.

## Recovering both color restrictions from one row

In the setting of [the two fixed subsets](Erdos917/ProfileOpenPool.lean), let $a=|A|$, let $m_I(x)$ count the nonneighbors of $x$ in $I$, and put $\Delta_I(x)=aq-m_I(x)$. Write $P,Q$ for the exceptional subsets of $B,C$. At a normalized deletion $xy$ with $x\in A$, the other endpoint $y$ may lie outside the three parts.

* [`Profile.Pools.open_dichotomy`](Erdos917/ProfileOpenPool.lean) excludes opposite principal colors on $B\setminus P$ and $C\setminus Q$.
* [`Profile.Pools.full`](Erdos917/ProfileRestore.lean) extends the exclusions to all of $B,C$ if $|P|\le\Delta_B(x)$ **or** $|Q|\le\Delta_C(x)$. A [single point with the opposite orientation](Erdos917/ProfileShadeLoad.lean) would require too many points of the other color on the other side.
* [`Profile.Parts.restores_small`](Erdos917/ProfileFullShade.lean) gives this condition on every row when $|P|+|Q|\le aq+r$, where $r$ is the allowed number of exceptions to a principal color pair. [`Profile.restored_cost`](Erdos917/ProfileRestoreCount.lean) bounds the missing pairs on rows satisfying the criterion.
* [`Profile.Pools.both_caps`](Erdos917/ProfileSharpContact.lean) gives $d_A(u)\le r+\min(m_A(y),m_A(z))$ under its fixed point tests when $u$ touches accepted points $y,z$ on opposite sides.

## Two degree tests for one list

Use the sets $K_w(J)$ from the earlier selection of exceptional rows. For $s>1$ choose $J_w$ maximizing $s|K_w(J)|-|J|$. The [scaled selection](Erdos917/ProfileScaledCut.lean) gives $|J_w|\le s|U|$ and $s d_{U\setminus K_w}(j)\le m_A(j)$ for each retained neighbor $j$ of $w$, where $K_w=K_w(J_w)$. Discard targets in $J_w$ and targets with more than $\varepsilon$ remaining reversals. With the column weights and fixed point tests in [`Profile.Ballots.useful`](Erdos917/ProfileScaledLoss.lean), the lost weight is at most

$$
 s|U|+\frac{|U|}{\varepsilon}\left(|A|\eta+\frac{2\delta}{\eta}\right).
$$

Suppose $m_B(x)+\varepsilon\le g$ at the surviving targets and $sr+\rho\le(s-1)\xi$. The [degree test](Erdos917/ProfileScaledMark.lean) and [restoration inequality](Erdos917/ProfileScaledPlan.lean) have two consequences for a right witness $j$.

1. Its degree into $B\setminus U$ is at most $g+r$.
2. If it is retained and $d_A(j)+d_B(j)\ge |A|+g-\rho$, then $d_B(j)\le g+\xi$.

[`Profile.Subrect.narrow_witness`](Erdos917/ProfileNarrowList.lean) uses both restrictions in choosing a list. [`Profile.narrow_bound`](Erdos917/ProfileNarrowBound.lean) applies the finite two-price estimate with this list, given the bridge, private set and weight hypotheses. [`Profile.scaled_bound`](Erdos917/ProfileScaledBound.lean) uses the second test alone.

For a separate real estimate let $J\le N+L$, $L\le Z(p+R)$ and $\rho N+\kappa R\le D-X$. If $q\le C\rho$ and $qZ\le C\kappa$, then [`Profile.short_list_payment`](Erdos917/ProfileNarrowPrice.lean) gives $qJ\le C(D-X)+qZp$ for $N,R,q,C\ge0$. With $X\ge0$, [`Profile.short_list_product`](Erdos917/ProfileNarrowPrice.lean) substitutes that bound into $tK^2\le qX(J+K)$. Applying this estimate requires a proof of the list and cost hypotheses.

## Square root weights for variable requests

Let the rows have a probability distribution and let $f_x\in[0,1]$ have mean $m$. For each entry $e$ in row $x$ take a request $a_e$ with $0\le a_e\le 1-f_x$. For nonnegative entry weights $\omega_e$ assume the rows satisfy $(H-q f_x)(1-f_x)\le g_x+H h_x$, $\mathbb E h_x\le E$ and $\mathbb E g_x\le\sum_e\omega_e a_e$. Write $c=\sqrt{4/27}$ and $L=((H-qm)(1-m)-HE)_+$.

The test in [`Profile.RootTest.product`](Erdos917/ProfileRootProduct.lean) requires, for $0\le s\le1$ and $0\le v_x\le1$ with $v_x f_x\le c$,

$$
 \alpha\sum_e\omega_e v_{x(e)}(2s\sqrt{a_e}-s^2 a_e)
 \le cX+z+\alpha s^2Y\,\mathbb E v_x .
$$

For nonnegative parameters $H,q,\alpha,X,Y,z$ this implies

$$
 \alpha L^2\le (cX+z)(\sqrt{1-m}\,Y+L).
$$

The proof uses [the choice](Erdos917/ProfileRootWeight.lean) $v_x=\sqrt{1-f_x}$ and [a lower bound for the sum of requests](Erdos917/ProfileRootMass.lean). The rational inequality $c\le 77/200$ is also verified. This is a conditional estimate on finite sums.

## Using only the rows with a consistent color order

Suppose the degree and coloring hypotheses in `Profile.Probe` hold. Write $a=|A|$ and $d_X(p)=|N(p)\cap X|$. Assume `Profile.Anchors` on a subset $W\subseteq A$ of the rows, with the same columns $B,C$ and tolerance $r$. The following are estimates for points in the tested set $R$.

* When $a\le |W|+|B|$ and $|C|\le|B|$, a point $p$ touching $A$ satisfies $d_B(p)+d_C(p)\le |B|$. The deficit $(a(1+q)-d_A(p)-d_B(p)-d_C(p))_+$ is at least $(a\beta-d_A(p))_+$. See [`Profile.Probe.oriented_total` and `Profile.Probe.oriented_price`](Erdos917/ProfileGoodPayment.lean).
* Put $V_\rho=\{p\in R:d_B(p)>0,\ d_A(p)\ge a-\rho\}$. If $|W|\ge a\beta+\rho$, every point of $V_\rho$ avoids $C$ by [`Profile.Anchors.close_avoids`](Erdos917/ProfileGoodTriple.lean).
* Let $p\in V_\rho$ be adjacent to $u\in R$. If $u$ touches $A$ and $|W|\ge 2a\beta+\rho$, then $d_B(u)\le aq$ by [`Profile.Anchors.neighbor_B`](Erdos917/ProfileGoodAdjacent.lean). If $u$ touches $B$, then $d_A(u)+|W|<a(1+2\beta)+\rho$ by [`Profile.Anchors.neighbor_A`](Erdos917/ProfileGoodOverlap.lean). Thus $V_\rho$ is [independent](Erdos917/ProfileGoodSeparate.lean) when $|W|\ge2a\beta+2\rho$.

There is also a way to charge missing pairs on the selected rows. For $|Q|<aq$ and $M(A,C)\le(a-H)(aq-|Q|)$, [`Profile.restored_allowance`](Erdos917/ProfileGoodAverage.lean) gives $H\le |W|$ and $Haq+M(W,C)\le |W|aq$ for the specific set `restored`. Here $M$ counts missing pairs. This last arithmetic bound uses no coloring hypothesis.

## Counting classes of columns separated by cuts

In a bipartite graph on $X,Y$, write $N_y\subseteq X$ for the neighbors of $y$ and $M_y\subseteq N_y$ for the marks. Suppose each marked edge is a bridge in at least one witness rectangle $P_i\times Q_j$. A [cut](Erdos917/ColumnCut.lean) labels rows and columns by bits that agree across every edge of that rectangle except its target.

Fix any $A_y\subseteq M_y$ of retained marks. For each rectangle, put two columns of $Q_j$ in the [same class](Erdos917/ColumnCutClass.lean) if their bits agree on every cut of the original rectangle. Let $c_{ij}$ count the classes containing a column $w$ with $A_w\cap P_i\ne\varnothing$. Set $T=\sum_y|M_y|$, $L=\sum_y|M_y\setminus A_y|$, and $B_x=\{y:x\in A_y\}$. Let $S_h$ count pairs $(x,y)$ with $y\in B_x$ and $y\in Q_j$ for some $j$ satisfying $|B_x\cap Q_j|\le h$.

For integers $h\ge1$, [`ColumnElim.fragment_exact`](Erdos917/ColumnActual.lean) gives

$$
 hT\le h(L+S_h)+(h+1)\sum_{i,j}(c_{ij}-1)_+.
$$

One label per rectangle can be absorbed by the row terms in the [dimension argument](Erdos917/ColumnRowSpace.lean). A row with a retained position outside the selected targets needs no new dimension. Every other row containing a selected target accounts for at least $h+1$ targets.

Now discard all marks lying in any $M_y\cap P_i$ of size $\le k$. If $c_{ij}>0$, then [`ColumnElim.cutClass_rows`](Erdos917/ColumnCutRows.lean) implies that $d_{ij}=|\bigcup_{w\in Q_j}(M_w\cap P_i)|$ is at least $1+kc_{ij}$. In a [split by a cut](Erdos917/ColumnCutSplit.lean), the two sets of rows overlap in at most the target row. If private selections from the two families have sizes at most $n_L,n_R$, [`ColumnElim.excess_count`](Erdos917/ColumnFragmentCost.lean) yields

$$
 khT\le 2kh\big((k+1)n_L|Y|+(h+1)n_R|X|\big)
            +(h+1)\sum_{i,j}(d_{ij}-k-1)_+ .
$$

Applying these bounds to rule out a positive density of marks still requires control of the final sums.

## A forced pattern when the matching number squared is small

Let $G_n$ be six-chromatic and edge-critical for all sufficiently large $n$. Take a set $B_n$ of $o(n)$ vertices and a bound $\mu(G_n-B_n)\le m_n$, where $\mu$ denotes induced matching number. Suppose

$$
 m_n^2=o(n\log n).
$$

Fix $\varepsilon,\eta>0$, put $\delta=(\varepsilon/18)^3/6$ and $L=\max(1,3/\delta)$. [`ColumnElim.twin_limit`](Erdos917/ColumnTwinLimit.lean) gives the following conclusion for every sufficiently large $n$ for which $|E(G_n)|\ge(1/4+\varepsilon)n^2$.

There are disjoint sets $X,Y$ outside $B_n$. Every edge between them has a bridge certificate. An edge $xy$ is eligible when it has such a certificate using two witnesses $p,q$ outside $B_n$. This means $p$ is adjacent to $x$, $q$ to $y$, and $xy$ is a bridge in the bipartite graph of $G_n$ between $X\cap N(p)$ and $Y\cap N(q)$. More than $\delta n^2$ edges are eligible.

For more than $n/L$ centers $u\in Y$, there is a directed graph $D_u$ on $X$ with the following properties.

* It has more than $2n^{3/2-\eta}$ arcs.
* For every arc $(x,z)$, the ends are distinct and $xu,zu$ are eligible. Some $q\notin B_n$ satisfies $Y\cap N(x)\cap N(z)\cap N(q)=\{u\}$. This witness may depend on the arc.
* For each arc $(x,z)$ there are at least $n^{1/2-\eta}$ choices of a third vertex $v$ with $(z,v),(v,x)\in D_u$.

The assertion also holds with the shores exchanged, on the same rectangle. All neighborhoods and bridge tests use the original graph. The powers in the two size bounds use $\sqrt n$ and $\exp(\eta\log n)$ in Lean.

The matching hypothesis alone gives a necessary structure. [`ColumnElim.upper_of_absent`](Erdos917/ColumnTwinLimit.lean) gives the eventual upper bound $(1/4+\varepsilon)n^2$ under the additional assumption that this pattern is eventually absent for some fixed $\eta>0$. The earlier [fourth power criterion](#the-fourth-power-condition-after-vertex-deletion) requires no such assumption.

### Where the directed graphs come from

In a table of $n$ rows and $n$ columns let $M$ be the private selection bound and let each pair of distinct rows have at most $K$ conflict columns. Take $K\ge\sqrt n$, $L\ge1$ and put

$$
 E=\exp\!\left((310+5\log L)(1+35840 L^2 MK/n)\right).
$$

Assume $EK\le n$. Within each column retain eligible rows with at most $LK$ conflicts there. Include a loop at every retained row for the first triangle count. In the last two table bounds only triples of distinct rows are used.

| Lean theorem | Statement |
| --- | --- |
| [`Variation.conflict_column`](Erdos917/VariationConflict.lean) | With at least $2n^2/L$ eligible cells, some column has more than $16LnK^2/E$ ordered triangles including repeats. [The proof](Erdos917/VariationColumn.lean) counts the sampled indices of a triangle with just one charge. |
| [`Variation.many_columns`](Erdos917/VariationMany.lean) | At density at least $3/L$, more than $n/L$ columns have over $10LnK^2/E$ ordered triangles on distinct rows. [Removing the repeated rows](Erdos917/VariationDistinct.lean) costs at most $6LKn$ per column. |
| [`Variation.supports`](Erdos917/VariationClusters.lean) | In each of these columns, more than $2nK/E$ arcs can be retained with at least $K/E$ directed returns at every arc. [The choice](Erdos917/VariationSupport.lean) maximizes $E$ times the ordered triangle count minus $3K$ times the arc count. |
| [`ColumnElim.after_excess`](Erdos917/ColumnAfter.lean) | A dense residual rectangle exists with both witnesses outside the deleted set. [Transposition](Erdos917/ColumnDenseBare.lean) preserves the count. |
| [`ColumnElim.forced_centers`](Erdos917/ColumnTwin.lean) | The finite theorem applies the table bound twice, with $M=30m$ and $K\ge\max(\sqrt n,30m)$. The source gives the full deletion and size conditions. |
| [`ColumnElim.SquareLog.scale`](Erdos917/ColumnSquareLog.lean) | Taking $K=\max(\sqrt n,30m_n)$ gives $EK\le n$ and $E\le n^\eta$ eventually under the second power assumption. |

## A smaller finite threshold for matching bounds

Let $G$ be an $n$-vertex six-chromatic edge-critical graph. Fix $\varepsilon>0$ and put $\delta=(\varepsilon/18)^3/6$. Assume $\delta n>1$. Delete a vertex set $D$ of size at most $\delta n/2$ and write $m,k$ for upper bounds on the induced matching numbers of $G-D,G$, respectively. Choose $K\ge\max(30k,\sqrt n)$, $L\ge1$, $L\delta\ge4$. Define

$$
F_L(u)=(310+5\log L)u+\frac{3}{40}u^2(1+\log u).
$$

[**Variation.sharp_edge**](Erdos917/VariationFinite.lean) proves

$$
 F_L\left(1+\frac{35840L^2(30m)K}{n}\right)\le\log(n/K)
 \quad\Longrightarrow\quad |E(G)|<(1/4+\varepsilon)n^2.
$$

This improves the finite test with $(10000+5L)u^2(1+\log u)$. The order of growth for fixed $L$ is unchanged. The [table extraction](Erdos917/VariationTable.lean) holds independently of the displayed logarithmic condition.

| Lean theorem | Role |
| --- | --- |
| [Variation.dense_table](Erdos917/VariationTable.lean) | An excess of edges forces disjoint shores with bridge certificates and at least $2n^2/L$ eligible cells. The residual private-set and opposite trace bounds are $30m$ and $30k$. |
| [Variation.sharp_necessary](Erdos917/VariationSharp.lean) | For a general table with capacity $M$, at most $K$ conflict columns per pair of distinct rows and at least $2n^2/L$ eligible cells, $\log(n/K)<F_L(1+35840L^2MK/n)$. |
| [Variation.compact_selection](Erdos917/VariationCompact.lean) | For $t\ge1$ sample indices, $4t^7 L^{5t}e^{3B}K\le n$ implies $tn\le35840L^2MK$. The [integer choice](Erdos917/VariationShort.lean) is $B=100t+\lfloor t^2\log(1+t)/40\rfloor+1$. |
| [Variation.failed_sample](Erdos917/VariationFailed.lean) | Under the sample hypotheses, failure of the bound on $tn$ forces optimizing weights of total mass more than $tsa/28$ on the graph of copies, with $s$ common rows and $a=n/(256L^2Ks)$. |

### The two weight changes

For a charged graph use the price $1$ within classes and $1/t$ between classes. Let $P(X,Y)$ sum the prices of ordered edges from $X$ to $Y$, weighted by $w_xw_y$. At an optimum let $Z=\sum w_x$, and let $R_w,I_w$ count ordered triangles with multiple charges and triangles within a single class, respectively, weighted by $w_xw_yw_z$.

For $r\ge1$ with $(1+r)w_x\le1$, increase weights by $rw$ on $X$ and remove the weights on $Y$. Compare with the opposite change divided by $r$. For disjoint sets [Variation.two_prices](Erdos917/VariationTrade.lean) gives

$$
2rP(X,Y)\le r^2P(X,X)+P(Y,Y)+
 \frac rB\left(\log(1+r)w(X)+\log(1+1/r)w(Y)\right).
$$

[Variation.high_mass](Erdos917/VariationOverlap.lean) applies this to the incoming neighbors of a pivot that have enough weight in a chosen part of its class. Summing over pivots gives [Variation.needed_triangles](Erdos917/VariationLedger.lean),

$$
(90r-t^2r\log(1+r)/B-t/B)Z\le(2r+tr^2)R_w+t I_w.
$$

With $r=t$, [Variation.refined_large](Erdos917/VariationRefined.lean) recovers the independent set estimate with $t^2\log(1+t)\le40B$, in addition to the basic cost, size and exceptional triangle hypotheses.

## Paying for all three sets of contacts

[Profile.matching_charge](Erdos917/ProfileMatchingCharge.lean) and [Profile.FullCharges.unit](Erdos917/ProfileUniformCharge.lean) give the following uniform estimate. Fix $\delta,\varepsilon>0$. There are $c>0$ and $N$ such that any six-critical graph on $n\ge N$ vertices with induced matching number at most $cn$ admits a set $R$ missing at most $\varepsilon n$ vertices. This same set works for **every** three-part core as below.

Use the independent sets in [Profile.Parts](Erdos917/ProfileParts.lean), with $A,B,C\subseteq R$, $a=|A|$, $|B|=a(1+q-\beta)$ and $|C|=a(q+\beta)$. Let $O$ be the outside set. Assume $0<q\le\beta\le1/2$, $2q+\beta\le1$, $aq\ge\delta n$, internal degrees strictly above $a(1+q)+e$ for an integer $e\ge\delta n$, and at most $a^2q$ missing pairs between $B$ and $C$. Define

$$
 H(I,j)=\sum_{p\in O,\ d_I(p)>0}(j-d_I(p))_+,\qquad
 D=\sum_{p\in O}(a(1+q)-d_A(p)-d_B(p)-d_C(p))_+ .
$$

Then

$$
 H(A,\lfloor a\beta\rfloor)+H(B,\lfloor aq\rfloor)+H(C,\lfloor aq\rfloor)
 \le D+\varepsilon n^2 .
$$

A single edge counts as a contact. The price lists use the whole of each part. [Profile.FullCharges.pays](Erdos917/ProfileUniformCharge.lean) gives a version for different thresholds and cost coefficients.

The main new degree test is [Profile.SpineTests.contact_cap](Erdos917/ProfileSpineBound.lean). Under its explicit degree margins, vacancy bound and simultaneous tests, if $p$ has even one neighbor in $B$, then $d_A(p)+d_C(p)\le a+r$. [Profile.Reaches.descend](Erdos917/ProfileSpine.lean) selects an even path to a vertex with many possible final edges. [Profile.Terminal.choose](Erdos917/ProfileTerminalChoice.lean) chooses one endpoint $z$ with few earlier neighbors and few failed tests. Now the deletion of $xz$ tests even a row $x$ that misses $p$. The [incidence sums](Erdos917/ProfileSpineTotals.lean) use this extra information.

[Profile.SpineTests.margin_sq](Erdos917/ProfileSpineMargin.lean) handles the exact vacancy threshold. The [pointwise payment](Erdos917/ProfileUnrestricted.lean) is then summed over the outside set. [Profile.wide_cores](Erdos917/ProfileWideCores.lean) supplies a common retained set from the induced matching bound.

This controls the available prices. A matching lower estimate on required prices in all cases would be an additional step toward the density problem.

## Separating single contacts in a three-part core

Let $a=|A|$ and $T=B\cup C$. In [Profile.Parts](Erdos917/ProfileParts.lean) the parts are independent, $|B|=a(1+q-\beta)$, $|C|=a(q+\beta)$ and each internal degree exceeds $a(1+q)+r$. Here $0<q\le\min(\beta,1-\beta)$. Take the deletion and retained set assumptions of [Profile.Probe](Erdos917/ProfileProbe.lean). Also assume [Profile.WideReady](Erdos917/ProfileManyTests.lean) with $kaq\ge2|T|$. For any set of up to $k$ retained vertices, at most $r^2$ targets across $A,T$ fail the simultaneous color test. [Profile.Parts.wide_ready](Erdos917/ProfileManyTests.lean) derives this from uniform bounds on exceptional edges and individual test failures.

If a retained vertex $p$ has $d_A(p)\ge a(1-q)$, then **no path in $G[T]$ joins a neighbor of $p$ in $B$ to a neighbor of $p$ in $C$**. This is [Profile.Probe.separate_contacts](Erdos917/ProfilePathSeparation.lean). In particular, if the number of missing $B,C$ pairs is at most $a^2q$, [Profile.Probe.single_shore](Erdos917/ProfileShoreJoined.lean) forces one of the two neighborhoods to be empty.

The proof permits a single neighbor in each part. On a shortest path with $m$ positions, each vertex of $T$ sees at most two positions. For each position, at most $r$ neighbors of $p$ in $A$ see every other position. A successful deletion test would force alternation with incompatible endpoint colors. Combining the two counts gives $2d_A(p)+(m-4)aq<2a$, which excludes $m\ge6$. For $m=2,4$, [Profile.Probe.endpoint_pair](Erdos917/ProfilePathShort.lean) supplies the stronger endpoint degree sum. The missing pair criterion follows by counting two disjoint empty rectangles in [Profile.Parts.split_cost](Erdos917/ProfileTwoBlocks.lean).

## Four rectangles for one split

Use [Profile.Parts](Erdos917/ProfileParts.lean) with $a=|A|$, $|B|=a(1+q-\theta)$, $|C|=a(q+\theta)$ and trace bound $r$. For $x\in A$ write $m_I(x)=|I|-d_I(x)$ and $\Delta_I=aq-m_I(x)$. Let $M(I,J)$ count the missing pairs between two sets. If $2M(B,C)<a^2\theta(1-\theta)$, [Profile.Parts.pools](Erdos917/ProfilePoolDegree.lean) supplies two fixed exceptional sets $P\subseteq B$, $Q\subseteq C$. Put $p=|P|$, $z=|Q|$, and

$$
 M_0=p(a\theta-z)+z(a(1-\theta)-p).
$$

Label the two principal colors at $x$ in a [normalized deletion](Erdos917/RegionDye.lean) by their order of frequency on $B$. If either reversed color class occurs on its part, [both](Erdos917/ProfileShadeLoad.lean) exceed their respective row margins. In this case [Profile.Pools.split_cost](Erdos917/ProfileSplitCost.lean) gives

$$
 M(B,C)\ge M_0+p(\Delta_C-r)+z(\Delta_B-r).
$$

In fact, if $U\subseteq P$ and $V\subseteq Q$ are the two reversed classes, count missing pairs on $U\times(C\setminus V)$, $(B\setminus U)\times V$, $(P\setminus U)\times(C\setminus Q)$ and $(B\setminus P)\times(Q\setminus V)$. The [rectangle inequality](Erdos917/ProfileResidualCorners.lean) allows the actual classes to be smaller than the exceptional sets.

[Profile.Pools.recover_anchors](Erdos917/ProfileRecover.lean) gives the full color restrictions on rows where the displayed inequality fails or one of the original size tests succeeds. [Profile.Pools.split_all](Erdos917/ProfileSplitAll.lean) gives them on every row if $M(B,C)<M_0+\min(p,z)aq-pr$. These are assertions about each available normalized deletion. They also cover a second endpoint outside the core.

## One column for both estimates

A [contact plan](Erdos917/ProfileContactPlan.lean) for $P$ associates to each column $w$ a set $J_w\subseteq A$ and a nonnegative discount $d_w$ with $|J_w|+d_w\le p$. Define the [clipped loss](Erdos917/ProfileClippedPlan.lean) by

$$
 L_w=\sum_{x\in J_w}\min\{aq-m_B(x),d_w\}.
$$

For any nonempty column set, [Profile.ContactPlan.transfer_column](Erdos917/ProfileTransferChoice.lean) selects **one** column $w$ in that set such that, writing $j=|J_w|$,

$$
 L_w\le j(p-j),\qquad L_w+M(A,B)+M(A\setminus J_w,C)\le a^2q.
$$

The same $L_w$ bounds the [weighted loss](Erdos917/ProfileClippedTotal.lean) for every choice of target entries with weights dominated by nonnegative column weights of sum at most one. The column can be fixed before choosing those weights.

For $0<\tau\le aq$, suppose either $\tau\le aq-z$ or

$$
 M(B,C)<M_0+p(aq-r)-(p-z)_+\tau.
$$

Write $W_J$ for the recovered rows in $J\subseteq A$. [Profile.RecoverCut.charge](Erdos917/ProfileSplitFloor.lean) gives

$$
 (|J|-|W_J|)\tau+M(W_J,C)\le M(J,C).
$$

In particular, use $J=A\setminus J_w$. If $a^2q-M(A,B)-L_w\le (|J|-g)\tau$, then [Profile.RecoverCut.transfer](Erdos917/ProfileSplitFloor.lean) gives $|W_J|\ge g$ and $|W_J|aq-M(W_J,C)\ge gaq$. These are finite results for the specified core and contact plan.

## One choice of sets for all deletions

Retain the notation of [the rectangle count](#four-rectangles-for-one-split). Set $g=a(1-\theta)$, $t=a\theta$, $e=aq-r$ and suppose $2\theta\le1$. Under [the enlarged range](Erdos917/ProfileShiftedColor.lean)

$$
 4M(B,C)<2(g+e)t-e^2,
$$

[Profile.Parts.uniform_sets](Erdos917/ProfileCommonColors.lean) supplies fixed $P,Q$ for every available normalized deletion at a row in $A$. Of the two principal colors, the one less frequent on $B$ is absent from $B\setminus P$ and the other is absent from $C\setminus Q$. In a tie the ordering can be chosen either way. The [common pair](Erdos917/ProfileCommonPair.lean) satisfies

$$
 pt\le M(B,C),\quad zg\le M(B,C),\quad M_0+e\min(p,z)\le M(B,C).
$$

Every exceptional vertex has at most $aq$ neighbors in the opposite retained part. Every retained vertex has more than $aq$. The [union calculation](Erdos917/ProfileReversalUnion.lean) keeps the two sets on the smaller side of both size thresholds when the row changes. [Profile.Parts.common_recovered](Erdos917/ProfileCommonRecover.lean) restores the full restrictions on the recovered rows.

[Profile.Parts.range_closed and uniform_sets_316](Erdos917/ProfileCommonRange.lean) give two sufficient tests. The first allows $2M(B,C)\le gt$ including equality. The second uses $M(B,C)\le a^2q$, $200r\le aq$ and $q/\theta\le79/250$. The ratio concerns the core dimensions.

## Opposite exclusions at all targets

The [crossing argument](Erdos917/ProfileCrossing.lean) keeps separate estimates on two rectangles after taking a union. This allows $2M(B,C)<(g+\Omega)t$ with a common lower bound $\Omega$ on the sum of the two row margins after the traces have been removed. The default is $\Omega=aq-r$. The [row hypotheses](Erdos917/ProfileShiftedColor.lean) allow a larger value. [Profile.CommonPair.caps and kept_cost](Erdos917/ProfileCommonPair.lean) give

$$
 2p\le g+\Omega,\qquad 2z\le t+\Omega,\qquad 2(p+z)\le g+t+\Omega,
 \qquad M_0+\Omega\min(p,z)+M(B\setminus P,C\setminus Q)\le M(B,C).
$$

[Profile.Parts.uniform_sets_third](Erdos917/ProfileThird.lean) uses $M(B,C)\le a^2q$, $3q\le\theta$, $2\theta\le1$ and at least $a(1+q)+2r+\eta$ neighbors in $B\cup C$ at each row for some $\eta>0$. It gives both sets with $\Omega=aq+\eta$, the color restrictions on the retained columns, and the full color restrictions on the recovered rows. This is a selection theorem for a three-part core. It makes no assertion about a density of $1/3$.

Put $X=B\setminus P$ and $Y=C\setminus Q$. [Profile.Parts.both_sides](Erdos917/ProfileTwoSides.lean) records the two opposite exclusions on $X,Y$ for every normalized deletion at a row of $A$, without restricting the other endpoint. The following tests use the fixed-vertex test hypotheses in [Profile.Probe](Erdos917/ProfileProbe.lean). Write $d_I$ for the number of neighbors of a retained point in $I$.

* A contact in each of $A,X,Y$ gives $d_B+d_C\le2aq$ by [Profile.TwoSides.contact_total](Erdos917/ProfileTwoSides.lean). The [simultaneous payment](Erdos917/ProfileContactSum.lean) then covers all three positive parts at cutoffs $a\theta,aq,aq$ on $A,X,Y$ if $\theta+3q\le1$ and the stated degree test holds on $Y$.
* With contacts in $A,Y$ and $d_B>aq$, [Profile.TwoSides.thin_neighbor](Erdos917/ProfileThinNeighbor.lean) gives a neighbor in $B$ with at most $r$ neighbors in $Y$. If $d_B+d_C>2aq$, then $d_B\le p$ and $d_Q+aq<z$. Consequently [Profile.TwoSides.single_bound](Erdos917/ProfileContactRoom.lean) gives $d_B+d_Q\le\max(2aq,aq+z,p+z-aq)$. The [one-sided payments](Erdos917/ProfileContactRoom.lean) use this estimate when the first charge is positive.

## Three prices on one pair of sets

[Profile.matching_third](Erdos917/ProfileThirdMatching.lean) gives the following result. For any $\delta,\varepsilon>0$ there exist $c>0$ and $N$ such that every graph with `EdgeCritical G 5`, order $n\ge N$ and induced matching number at most $cn$ has one retained set $R$ satisfying [Profile.ThirdCharges](Erdos917/ProfileThirdUniform.lean) and the earlier [Profile.FullCharges](Erdos917/ProfileUniformCharge.lean) estimate. In particular $|V\setminus R|\le\varepsilon n$.

Use any admissible [core](Erdos917/ProfileParts.lean) in $R$ with $a=|A|$, $|B|=a(1+q-\theta)$, $|C|=a(q+\theta)$, $3q\le\theta\le1/2$, $aq\ge\delta n$, at most $a^2q$ missing pairs across $B,C$ and every internal degree greater than $a(1+q)+e$ for an integer $e\ge\delta n$. For the entire core [Profile.SpineTests.choose_third](Erdos917/ProfileThirdChoice.lean) chooses one pair $P,Q$ and provides the two orientations of the tests on that pair. It also gives the color restrictions on the recovered rows. The estimates use the following [prices](Erdos917/ProfileAcceptedPrice.lean) at a vertex $v$. Write $I_0=B\setminus P$ for $I=B$ and $I_0=C\setminus Q$ for $I=C$.

* $X=(a\theta-d_A(v))_+$ if $v$ has a neighbor in $A$, and zero otherwise.
* If $v$ has a neighbor $y\in I_0$ with $d_A(y)\ge a(1-\theta)$, set $Y_I=\max\{0,\min\{aq-d_{I_0}(v),a(1+q)-d_A(v)-d_I(v)\}\}$. In all other cases set $Y_I=0$.
* Put $D=(a(1+q)-d_A(v)-d_B(v)-d_C(v))_+$.

There is an integer $r$ with $2r\le\varepsilon n$ for which [Profile.SideTest.payment](Erdos917/ProfileDualPrice.lean) gives $X+Y_B+Y_C\le D+2r$ at every point in $R$. Over the outside set $O$, including any discarded points, the estimate is

$$
  \sum_{v\in O}(X(v)+Y_B(v)+Y_C(v))\le \sum_{v\in O}D(v)+\varepsilon n^2.
$$

The [sum](Erdos917/ProfileThirdSum.lean) uses the bound $a$ once per discarded point. In the [single-price case](Erdos917/ProfileSinglePrice.lean) the difficult situation is $d_A(v)>a\theta+r$. If $y\in B\setminus P$ as above and $d_C(v)>r$, [Profile.SideTest.high_degree](Erdos917/ProfileSideTest.lean) forces $d_A(v)+d_P(v)+d_C(v)\le a$. The proof counts [two sets of sparse columns](Erdos917/ProfileLowColumns.lean). A violation would give [more than $a^2q+aqk/4$ missing pairs](Erdos917/ProfilePassageLimit.lean), with $k$ the extra degree margin. The same argument works with $B,C$ exchanged.

These are upper bounds on prices. Applying them to the extremal problem still requires appropriate cores, lower bounds on the prices and control of the remaining graphs.

## Two estimates for weighted entries

The next estimates require hypotheses on the weights and entry prices. Use a probability distribution on rows, a fraction $0\le f\le1$ on each row and entry fractions between zero and $1-f$. The row contribution, with the allowed loss added back, must cover $(H-qf)(1-f)$. Write $HE$ for the allowance on average.

* [Profile.EntryPrice.chord](Erdos917/ProfileChordProduct.lean) applies when the mean of $f$ is at most $m$, $0<m<1$, $k>0$, $(1+k)m\le k$, $q m\le H$ and $4kb\ge(1+k)^2$. Under its entry test, $L=((H-qm)\sqrt{1-m}-(1+k)HE)_+$ satisfies $\alpha L^2\le (bmX+z)(Y+L)$. The proof uses a [supporting line](Erdos917/ProfileChordTangent.lean). A [separate test](Erdos917/ProfileEntryTail.lean) bounds the mass of a set of rows on which $f$ is uniformly small.
* [Profile.ContactPlan.capture](Erdos917/ProfileCaptureColumn.lean) takes $f=m_B(x)/(aq)$ under the uniform distribution on $A$. The selected set $J_w$ carries at least $L_w/(a^2q)$ of the total mass of $1-f$. Now let $m$ be the exact mean of $f$. Suppose $|J_w|/a\le j\le1/2$, $j>0$, $1-m\le D$, $jD\le\ell\le L_w/(a^2q)$ and $\ell<D$. Then [the variance](Erdos917/ProfileCaptureVariance.lean) is at least $V=(\ell-jD)^2/(j(1-j))$, and [the mean of the square root of $1-f$](Erdos917/ProfileCaptureRoot.lean) is at most $R=\sqrt{(1-j)(D-\ell)}+\sqrt{j\ell}$. Under its weight and loss hypotheses [Profile.RootTest.concentrated](Erdos917/ProfileCaptureProduct.lean) gives

$$
 \alpha L^2\le (\sqrt{4/27}\,X+z)(RY+L),\qquad
 L=((H-qm)(1-m)-HE+qV)_+ .
$$

## Columns that require a discount

Use the notation of [the common set construction](#one-choice-of-sets-for-all-deletions) and let $B_0=B\setminus P$, $C_0=C\setminus Q$. For a normalized deletion at $xy$ with $x\in A,\ y\in B$, a vertex of $B$ with the shared principal color has at most $r$ common neighbors in $C$ with $y$. Its degree into $C$ exceeds $aq+r$. Thus [Profile.Parts.column_full](Erdos917/ProfileColumnVacancy.lean) gives both full color exclusions whenever $m_C(y)\le aq$.

Write $D_B=\{y\in B_0:m_C(y)>aq\}$. If there is a split at $x$, the [joint cost](Erdos917/ProfileJointVacancy.lean) gives

$$
 |D_B|(aq-z)\le M(B_0,C_0)\le M(B,C)-M_0-p(\Delta_C-r)-z(\Delta_B-r).
$$

[Profile.Ballots.thin_total](Erdos917/ProfileThinRequest.lean) uses the full request outside $D_B$. For nonnegative column weights $\phi$ of total at most one, the [clipped loss](Erdos917/ProfileClipFilter.lean) is at most $(\max_w L_w)\sum_{y\in D_B}\phi_y$. The [bridge certificates](Erdos917/ProfileThinMark.lean) use a [single bound on the payments](Erdos917/ProfileThinBound.lean).

An outside vertex $h$ with a contact in $A$ and $d_B(h)+d_C(h)>2aq$ cannot see both ends of an edge between $B$ and $C$ under the [fixed point tests](Erdos917/ProfileNoTriangle.lean). Consequently [Profile.Probe.inner_cost](Erdos917/ProfileInnerCost.lean) gives

$$
 M_0+M(B_0,C_0)+d_P(h)d_Q(h)\le M(B,C).
$$

If $h$ meets both retained parts, [Profile.Probe.kept_total](Erdos917/ProfileInnerCap.lean) also gives $d_A(h)+d_C(h)<a\theta$. The [payment for two retained contacts](Erdos917/ProfileInnerSingle.lean) uses a cutoff in the largest part determined by the preceding bound on the product.

## Remaining charges on a second list

If a vertex with degree $d$ into one part and missing degree $m$ into another has $q+m\le D+d,\ d\le q+\xi,\ 0\le D\le\rho<q$, then for $\rho>0,\ \xi\ge0$,

$$
 (1-D/\rho)m\le\frac{\xi+(\rho-\xi)_+^2/(4\rho)}{q+\xi}\,d.
$$

[Profile.residual_regular](Erdos917/ProfileResidualRatio.lean) provides a version with $m+\eta$ in the denominator, and [Profile.residual_test](Erdos917/ProfileResidualSum.lean) combines the remaining charge with a product bound.

For the second family of targets suppose each $v\in U$ has a [path of length three](Erdos917/ProfileRelay.lean) ending at $v$ and starting in a set that avoids color 1 in Lean's numbering. Suppose the first three vertices miss at most $t,\ell,\gamma$ rows, respectively. Under the weighted tests with error $\delta$, the [total weighted number of reversals](Erdos917/ProfileRelayMass.lean) at vertices of $U$ is at most $|U|(t+\ell+\gamma+3\delta)$. The [degree bound](Erdos917/ProfileRelayBlock.lean) rules out certain internal blockers. [Profile.relay_payment](Erdos917/ProfileRelayPayment.lean) gives a variable price and [Profile.Ballots.relay_total](Erdos917/ProfileRelayTotal.lean) sums it over the targets. The results here are finite inequalities under their stated hypotheses.

## An outside color count for a four-clique

This is a version of [Theorem R in Daniel Seijo's argument](https://github.com/palmentropyc/erdos-917-c/blob/eb0a75e96b09997c2720422cadaa88c180f680ef/PROOF.md#5-an-inequality-at-a-k4-with-one-arbitrary-edge). The bound below has additive loss five. Only the three edges at the center must survive in the narrow subgraph.

Let $G$ be six-chromatic and edge critical, and let $F\le G$ satisfy the narrow neighborhood condition. Consider a four-clique $a,b,x,y$ of $G$ with $ab,ax,ay$ in $F$. Put $N=N_F(a)$ and write $c_H(z)=n-d_H(z)$. Delete $au$ for $u\in N\setminus\{b,x,y\}$ and normalize a five-coloring on the four anchors. Let $E$ count the vertices outside $N$ using one of the colors of $b,x,y$.

[`Ray.Star.cost`](Erdos917/RayCost.lean) gives
$$
  2n+E\le 2c_F(a)+c_G(b)+c_G(x)+c_G(y)+5.
$$
[`Ray.triangle_cost`](Erdos917/RayMatch.lean) gives the bound with $E$ omitted even when there is no eligible $u$.

| Declaration | Role |
|---|---|
| [`Ray.Star.palette`](Erdos917/RayStar.lean) | Every retained neighbor other than the target uses a noncentral anchor color. |
| [`Ray.Pinned.new_slot`](Erdos917/RayClosure.lean) | Deleting the edge to the next vertex reveals a previously uncounted blocked color. |
| [`Ray.Star.stop`](Erdos917/RayCounting.lean) | At a maximal set of forced vertices the remaining test vertices have two choices each. |
| [`Ray.Star.slots`](Erdos917/RaySlots.lean) | Sums the counts of blocked and available colors. |
| [`Ray.Star.cover`](Erdos917/RayOutside.lean) | The vertices counted by $E$ cover all edges outside $N\cup\{a\}$ whose two ends see $u$ in $G$. |
| [`Ray.Star.matched`](Erdos917/RayMatch.lean) | A matching of such edges can replace $E$ on the left. |
| [`Ray.Star.match_miss`](Erdos917/RayMatch.lean) | For an arbitrary outside matching, add the number of outside nonneighbors of $u$ to the right. |
| [`Ray.Pocket.family`](Erdos917/RayPrivate.lean) | With a second center, a set of at least three suitable common neighbors supplies disjoint private edges. |
| [`Ray.Star.common_all`](Erdos917/RayTransfer.lean) | The common-neighbor version allows loss seven for sets of arbitrary size. |
| [`Ray.shared_sum`](Erdos917/RayTransfer.lean) | Sums the matched bound over all the tested third vertices adjacent to a given pair. |

The last result allows a pair joined only in $G$. The pair and every third vertex must lie in $N$, and one fixed endpoint of the pair must be distinct from and nonadjacent to $u$ in $G$. This is a local inequality. Changing the additive constant has no effect on a limiting density by itself.

## Testing repeated contacts with two samples

Let $G$ be six-chromatic and edge critical. Let $F\le G$ satisfy [the coupled neighborhood conditions](Erdos917/Coupled.lean). Fix four vertices $v_i$ spanning a clique of $F$. Write $L(z)$ for the set of indices $i$ for which $z$ misses $v_i$ in $F$, and $C_j$ for the number of vertices with $|L(z)|=j$. Put $S=\sum_i (n-d_F(v_i))$.

For samples $t,u$, count each $i\in L(z)$ once if at least one sample is adjacent to $z$ in $F$ and has list $\{i\}$. Multiply this count by three when $|L(z)|\ge 3$. Call the result $B(z,t,u)$. The samples can coincide with each other or with the anchors.

Take any integer weights $0\le w(t,u)\le H$ independent of $z$, and put $W=\sum_{t,u}w(t,u)$. They may depend on both samples' adjacencies to the anchors and to each other. [`Sample.seven_test`](Erdos917/SampleFour.lean) proves

$$
7nW+\sum_{t,u}w(t,u)\sum_z B(z,t,u)
\le W(4S+C_3+3C_4)+36Hn^2.
$$

For fixed $H$, division by $n^3$ makes the error at most $36H/n$. The seven vertices are the four anchors and $z,t,u$.

| Declaration | Role |
|---|---|
| [`Sample.Touch.in_cell`](Erdos917/SampleTouches.lean) | A sample that contributes to the count cannot be an anchor. |
| [`Sample.rare_size`](Erdos917/SampleTouches.lean) | For each $z,i$, at most one sample can contribute that label when $z$ has fewer than two contacts in the corresponding cell of $G$. |
| [`Sample.observed_weight`](Erdos917/SampleRows.lean) | If each row and column sum is at most $R$, the error in the weighted observation for each fixed $z$ is at most $24R$. |
| [`Sample.repeat_test`](Erdos917/SampleFour.lean) | Before using the entrywise bound, the error is $24nR+12W$ and the left side retains a further nonnegative term. |

## Counting only low-degree witnesses

Work in an edge-critical six-chromatic graph $G$. Let $a,b,c$ be a triangle and $A,B$ be disjoint sets outside it. Each vertex of $A$ sees $b,c$, and each vertex of $B$ sees $a,c$. Fix positive integers $r\le d\le 2r$ and nonnegative integers $i,j$. Choose $S\subseteq A$, $T\subseteq B$. Count a vertex $p$ on the first side if it misses $a$, sees a member of $S$, and satisfies
$$
 d\,|N_G(p)\cap A|+2\le 2ri+d .
$$
Let $P$ include all such vertices, and define $Q$ using $b,T,B,j$. This is the [supply condition](Erdos917/BudgetRank.lean) when $|S|\ge i+|P|$ and $|T|\ge j+|Q|$.

[`Budget.anchor_product`](Erdos917/BudgetProduct.lean) then bounds the number $M_F(A,B)$ of missing pairs for every spanning subgraph $F\le G$ by
$$
 d\,M_F(A,B)\ \ge\ r\,i j.
$$
The degree test always uses the larger sets $A,B$. The equation count only uses $S,T$. At [`Budget.full_rate`](Erdos917/BudgetProduct.lean) the two degree limits are $2i-1,2j-1$ and the lower bound is $ij$. At [`Budget.half_rate`](Erdos917/BudgetProduct.lean) the limits become $i,j$ and the bound is $ij/2$.

The proof adapts the trimming and rank argument of [Seijo's Theorem F](https://github.com/palmentropyc/erdos-917-c/blob/eb0a75e96b09997c2720422cadaa88c180f680ef/PROOF.md#3-missing-pairs-between-two-shores). The hypotheses here require neither a minimum vertex cover nor a narrow approximation. The next section includes the internal matchings under the narrowness hypothesis.

| Declaration | Role |
|---|---|
| [`Budget.of_anchors`](Erdos917/BudgetCuts.lean) | Each deleted cross edge determines a bridge in two witness neighborhoods. |
| [`Budget.Guard.only`](Erdos917/BudgetGuard.lean) | If a witness exceeds its degree limit while all opposite missing degrees are small, a second neighbor on the other side would give a four-cycle through the bridge. |
| [`Budget.test_product`](Erdos917/BudgetLines.lean) | An isolated position determined by a single equation can be used alongside positions determined by two equations. |
| [`Budget.rank`](Erdos917/BudgetRank.lean) | When all missing degrees are small, the rank bound already gives $ij$ missing pairs in $S\times T$. |
| [`Budget.Supply.erase`](Erdos917/BudgetTrim.lean) | Removing a vertex and reducing the reserve by one keeps the same witness set valid. |
| [`Budget.product`](Erdos917/BudgetProduct.lean) | Induction proves the estimate whenever every cross edge admits the specified cut. |

## An exact missing-pair bound with internal matchings

This section uses the matching parameter of [Theorem F in Daniel Seijo's proof](https://github.com/palmentropyc/erdos-917-c/blob/eb0a75e96b09997c2720422cadaa88c180f680ef/PROOF.md#3-missing-pairs-between-two-shores). His stated lower bound is $ij-2(i+j)$. [`Budget.full_product`](Erdos917/BudgetShore.lean) gives the finite bound

$$
 M_G(A,B)\ \ge\ i j .
$$

The difference is linear in the graph order. Removing this loss alone does not improve an asymptotic upper coefficient.

Let $G$ be edge critical and six-chromatic and let $F\le G$ be narrow. Take a triangle $a,b,c$ in $F$ and disjoint sets $A,B$ outside it. Each vertex of $A$ sees $b,c$ in $F$ and misses $a$ in $G$. Each vertex of $B$ sees $a,c$ in $F$ and misses $b$ in $G$. The count $M_G(A,B)$ is the number of nonedges in $A\times B$ in the original graph.

Choose a maximum independent set $U$ of $G[A]$. Write $K=A\setminus U$, $k=|K|$. For an integer $i\ge k$, let $L_i$ contain all $p\notin A\cup\{a\}$ missing $a$ in $G$ with at most $2i-1$ neighbors in $A$. The first reserve $i$ is the largest such integer with
$$
 i+\nu_G(K\cup L_i,U)\le |A|,
$$
where $\nu_G$ is the maximum size of a matching between the indicated sets. Define $j$ on $B$ with the roles of $a,b$ reversed. The theorem holds for every choice of the two maximum independent sets.

### Changing the degree threshold

[`Budget.Admissible.product`](Erdos917/BudgetShore.lean) allows integers $d>0$ and $r\le d\le 2r$. Change the test on each external witness to

$$
 d\,|N_G(p)\cap A|+2\le 2\big(d k+r(i-k)\big)+d
$$

and use the corresponding test on $B$. For **any** admissible reserves, $dM_G(A,B)\ge r i j$. At $d=2,r=1$ the first degree limit is $i+k$ and [`Budget.half_product`](Erdos917/BudgetShore.lean) gives $2M_G(A,B)\ge ij$ with the new reserves.

### How to follow the proof

| Declaration | Role |
|---|---|
| [`Budget.largest_exists`](Erdos917/BudgetObstruction.lean) | The reserve has a largest admissible value. |
| [`Budget.full_pool`](Erdos917/BudgetExtension.lean) | Identifies the matching domain at full rate with the union of $K$ and $L_i$. |
| [`Budget.admissible_iff`](Erdos917/BudgetObstruction.lean) | Converts the matching bound to a subset $S\subseteq U$ with $i+|P|\le |S|+k$, where $P$ contains every eligible witness touching $S$. |
| [`Budget.Demand.precise`](Erdos917/BudgetAugment.lean) | A prescribed set of matchable left endpoints can remain covered when reaching a specified matching size. |
| [`Budget.Largest.extend`](Erdos917/BudgetExtension.lean) | At the next threshold one matching covers $K$ and $|U|-i$ external vertices. |
| [`Budget.Extension.degree`](Erdos917/BudgetExtension.lean) | At full rate each selected external vertex has at most $2i+1$ neighbors in $A$. |
| [`Budget.no_cross`](Erdos917/BudgetCross.lean) | The four possible cross edges between two internal edges cannot all be present. Deleting $ca$ leaves at most three colors on the endpoints. |
| [`Budget.CoverSupply.pair`](Erdos917/BudgetCommon.lean) | An internal edge of $B$ misses at least $i$ pairs into $A$, counted with multiplicity. This also covers small shores. |
| [`Budget.CoverSupply.charged`](Erdos917/BudgetCharge.lean) | The two residual dimensions multiply and designated missing pairs can be counted separately. |
| [`Budget.light_full`](Erdos917/BudgetSmall.lean) | If both missing degrees are below their thresholds and the second reserve exceeds its cover size, the full product holds. |
| [`Budget.repair_or_tight`](Erdos917/BudgetTight.lean) | Hall's theorem either permits a single removal or supplies a tight family of matched pairs. |
| [`Budget.Tight.trim`](Erdos917/BudgetReduce.lean) | Removing a tight family keeps the witness and cardinality conditions. |
| [`Budget.step`](Erdos917/BudgetStep.lean) | The deleted pairs pay for the decrease of the product in either case. |
| [`Budget.exact_bound`](Erdos917/BudgetExact.lean) | Induction combines the cases for the formulation with explicit sets $S,P$. |

## Total deficit over common neighbors of a triangle

Keep the assumptions on $a,b,c,A,U$ and $i$ from the previous section at full rate. Let $D$ be any subset of the common $F$-neighbors of all three anchors. For $y\in D$ put $m(y)=|A\setminus N_G(y)|$ and $k=|A\setminus U|$. [`Budget.triangle_deficit`](Erdos917/BudgetTriangle.lean) proves

$$
 \sum_{y\in D}\max(0,i-m(y))\ \le\ i-k.
$$

[`Budget.retained_deficit`](Erdos917/BudgetTriangle.lean) also gives this bound when missing degrees are measured in $F$. The right side in [Seijo's Theorem D](https://github.com/palmentropyc/erdos-917-c/blob/eb0a75e96b09997c2720422cadaa88c180f680ef/PROOF.md#4-vertices-adjacent-to-the-whole-triangle) is $|U|$. Here $i\le |U|$, and every internal matching edge decreases the new right side by another unit for a fixed $i$. This is a finite improvement.

| Declaration | Role |
|---|---|
| [`Budget.common_binary`](Erdos917/BudgetTriangle.lean) | The common neighborhood of $b,c$ contains the other anchor $a$. Its removal leaves a two-colorable set containing all of $A$ and $D$. |
| [`Budget.fixed_spoke`](Erdos917/BudgetSpoke.lean) | Every deleted edge into $D$ admits a bridge with the same second witness $b$. |
| [`Budget.CoverSupply.spoke_point`](Erdos917/BudgetSpokePoint.lean) | If the first witness is too large, the single equation for the other side suffices. |
| [`Budget.CoverSupply.spoke_drop`](Erdos917/BudgetSpokePoint.lean) | A matched edge and a vertex of $D$ determine a missing pair that can be counted separately. |
| [`Budget.CoverSupply.spoke_rank`](Erdos917/BudgetSpokeRank.lean) | For a nonempty subset $Y$ where $m(y)<i$, the lower bound on missing pairs is $(i-k)(|Y|-1)+k|Y|$. |
| [`Budget.Admissible.full_deficit`](Erdos917/BudgetDeficit.lean) | It suffices to have an admissible reserve, a matching out of the cover, and an independent set of neighbors in $A$ for every vertex of $D$. |

## Nonbipartite intersections

Let $G$ be edge critical and six-chromatic, and let $ay$ be an edge of $G$. Suppose every vertex of a set $C$ sees $y$, misses $a$, and is distinct from $a$. For every two distinct vertices $x,z\in C$ assume that

$$
 G[(N(a)\cap N(x)\cap N(z))\setminus\{y\}]
 \quad\text{is not bipartite}.
$$

The odd cycle may vary with the pair. [`Budget.JointOdd.of_set`](Erdos917/BudgetOdd.lean) gives a special case when a single nonbipartite set works for all pairs.

In a five-coloring after deletion of $xy$, [`Budget.JointOdd.forced`](Erdos917/BudgetOdd.lean) forces every other vertex of $C$ to have the color of $a$. Otherwise the common neighborhood above would avoid three distinct colors. [`Budget.JointOdd.private_contact`](Erdos917/BudgetOddBound.lean) gives a neighbor of $x$ that misses $a$ and sees no other vertex of $C$.

If $|C|\ge3$, then $C$ is independent and [`Budget.JointOdd.cost`](Erdos917/BudgetOddCost.lean) gives $2|C|+1\le n-d_G(a)$. If also $C\subseteq A$ for a shore missing $a$, [`Budget.JointOdd.large`](Erdos917/BudgetOddBound.lean) gives $|C|+i\le |A|$ for any admissible reserve $i$, provided the cover can be matched into the independent set. The first inequality needs no triangle or retained subgraph.

## One vertex used in two matchings

Let $a,b,c$ be a retained triangle as above. Let $A$ be the shore missing $a$ in $G$ and seeing $b,c$ in $F$. Write $k$ for its minimum cover size and $i$ for any admissible reserve at full rate. Let $D$ now consist of vertices $y$ adjacent to $a$, distinct from $b,c$, each accompanied by $L(y),R(y)$ outside $D$. The precise assumptions are in [Shared](Erdos917/BudgetFive.lean).

* The five edges of the closed walk $b,c,L(y),y,R(y),b$ are in $G$. The edges $bc,bR(y)$ must be in $F$.
* Both chosen vertices see $a$ in $G$ and $L(y)\ne b$.

With $m(t)=|A\setminus N_F(t)|$, [`Budget.Shared.joint`](Erdos917/BudgetFiveTotal.lean) gives

$$
 \sum_{y\in D}\max\{0,i-m(y)-m(L(y))-m(R(y))\}\ \le\ i-k .
$$

The choices may repeat. If both maps are injective on $D$, [`Budget.Shared.matched`](Erdos917/BudgetFiveTotal.lean) gives
$$
 i|D|\le M_F(D,A)+M_F(L(D),A)+M_F(R(D),A)+i-k.
$$
For example, a vertex seeing just $a$ among the retained anchors can be chosen by both external matchings on the other shores. Its mates supply $L(y)$ on the shore missing $b$ and $R(y)$ on the shore missing $c$. Each individual matching supplies its own injection. No relation between the images of the two injections is required by the theorem.

| Declaration | Role |
|---|---|
| [`Budget.Shared.groups`](Erdos917/BudgetFive.lean) | The five vertices give a nonbipartite set in the neighborhood of $a$. |
| [`Budget.Groups.select`](Erdos917/BudgetChoice.lean) | For each deletion, each such set supplies a representative outside the three anchor colors. |
| [`Budget.Groups.columns`](Erdos917/BudgetGroupCut.lean) | Keeping a cross edge only if the row sees the whole set gives a bridge with a common second witness. |
| [`Budget.Shared.no_edge`](Erdos917/BudgetFiveQuiet.lean) | Deleting $ba$ shows that the common neighbors on $A$ are independent. |
| [`Budget.Groups.deficit`](Erdos917/BudgetGroupCut.lean) | The rank argument works for general nonbipartite sets under the independence condition. |
| [`Budget.Shared.missing`](Erdos917/BudgetFiveTotal.lean) | The missing degree in the restricted graph is at most the sum of the three displayed missing degrees. |

## Counting common rows at a matched edge

Take the two shores $A,B$ and the anchors $a,b,c$ above. Let $i$ denote an admissible reserve on $A$, $U$ a maximum independent set in $G[A]$ and $K=A\setminus U$. Write
$T(L)=A\cap\bigcap_{v\in L} N_F(v)$.
Each common row is counted once.

| Declaration | What Lean proves |
|---|---|
| [`Budget.Admissible.union_pair`](Erdos917/BudgetContactUnion.lean) | For an edge $xy$ of $G[B]$, $\lvert T(\{x,y\})\rvert+i\le\lvert A\rvert$. |
| [`Budget.Admissible.union_three`](Erdos917/BudgetContactUnion.lean) | For a triangle $L$ in $G[N_G(a)]$ avoiding $b$, $\lvert T(L)\rvert+i\le\lvert A\rvert+2$. |
| [`Budget.Shared.union_deficit`](Erdos917/BudgetJointUnion.lean) | For the five-cycles above, the sum of $(\lvert T(\{y,L(y),R(y)\})\rvert+i-\lvert A\rvert)_+$ is at most $i-\lvert K\rvert$ at full rate. |
| [`Budget.Links.weighted`](Erdos917/BudgetThirdUnion.lean) | With $R(y)$ fixed and the left partner varying over an eligible set $C$, nonnegative integer weights at most $H$ on the retained contacts give a weighted excess of at most $H\lvert C\rvert(i-\lvert K\rvert)$. |

Now fix $xy$ in $G[B]$ and $z\in T=T(\{x,y\})$. Let $X$ contain every vertex outside $A\cup\{a\}$ that misses $a$ in $G$. The [private neighbor argument](Erdos917/BudgetPrivateRow.lean) gives bounds at this particular $z$.

* [`Budget.linked_row`](Erdos917/BudgetRowPair.lean) gives $\lvert T\rvert\le m_K^F(z)+m_X^F(z)+1$.
* [`Budget.linked_double`](Erdos917/BudgetRowPair.lean) gives $2\lvert T\rvert\le\lvert V\setminus(N_F(a)\cup N_F(z))\rvert$. This counts common nonneighbors including $a,z$.
* [`Budget.active_row`](Erdos917/BudgetPrivateRow.lean) gives the first inequality for the entire set of rows that see some edge of $G[B]$ if $\lvert A\rvert\ge3$ and $z$ is one of those rows. The edge may vary with the row.

## Matching deleted spokes to actual color changes

Use a four-clique $v_0,\dots,v_3$ in $G$ with the three spokes at $a=v_k$ in a narrow $F\le G$. Take $N=N_F(a)$. A test target is any member of $N$ outside the four anchors. In a five-coloring after deleting $ax$, normalize the anchor colors to their indices. The three colors indexed by $i\ne k$ are the main colors. A fourth noncentral color is called the spare color. Write $c_H(p)=n-d_H(p)$.

Take a reference coloring at target $u$. For each vertex $p$, let $T(p)$ be any list containing every main color that occurs at $p$ in the normalized deletions. Let $E$ be the number of vertices outside $N$ with a main color in the reference coloring. Then [`Ray.Star.list_cost`](Erdos917/RayListCost.lean) gives
$$
  2n+E\ \le\ 2c_F(a)+\sum_p |T(p)|+5.
$$
The lists may be smaller than the sets of missing anchor colors. This sharpens a finite estimate used in [Seijo's Theorem R](https://github.com/palmentropyc/erdos-917-c/blob/eb0a75e96b09997c2720422cadaa88c180f680ef/PROOF.md#5-an-inequality-at-a-k4-with-one-arbitrary-edge).

| Declaration | Role |
|---|---|
| [`Ray.Response.bound`](Erdos917/RayMoves.lean) | A shared entry forces an entry at the first row's site. This implies Hall's inequalities for every subset of rows. |
| [`Ray.Star.select_changes`](Erdos917/RaySwitch.lean) | For any choice of one normalized coloring per test target, assign distinct pairs of vertices and main colors to the targets. Each pair is a change in its own deletion. |
| [`Ray.Star.color_space`](Erdos917/RaySpace.lean) | Counts the distinct changes and the reference positions simultaneously. Only the chosen colorings need to respect the lists in this statement. |
| [`Ray.Star.barred_match`](Erdos917/RayBarred.lean) | A matching outside the neighborhood and the excluded color positions are additive. |
| [`Ray.Star.force_remaining`](Erdos917/RayForced.lean) | Forcing a color by removing repeated contacts can be iterated. |
| [`Ray.Pocket.avoiding`](Erdos917/RaySpare.lean) | At a second center the private edges avoid every vertex with two contacts in the indicated set. |
| [`Ray.Star.repeat_cost`](Erdos917/RayJoint.lean) | The repeated contacts for the three main colors and an additional set of outside contacts give simultaneous corrections. |

### The injection

Let $X$ consist of the test targets except $u$. Write $f$ for the reference coloring, and choose a normalized coloring $g_x$ after each deletion $ax$ for $x\in X$. In row $x$ record every change to a main color at a vertex of $X$. Outside $X$ record only changes at neighbors of $x$ to $f(x)$. Mark one entry $(p,f(x))$ where $p$ blocks the recoloring of $x$ in $g_x$. It exists by criticality. The edge $xp$ is proper in $f$, so this is a change.

If a different row $y$ contains that marked entry, then $g_y(x)\ne f(x)$. The edge $xp$ is proper in that deletion. Also $g_y(x)$ is a main color by narrowness. Thus row $y$ has an entry at $x$. For any set of rows either all its sites occur among its entries, or some site $x$ is absent. In the latter case its marked entry is exclusive to row $x$. Induct after deleting that row. Hall's theorem now gives the injection. The changes are disjoint from all reference positions. These include $|N|-1$ positions in the neighborhood and $E$ outside it, while $|X|=|N|-4$.

### Repeated contacts

Say that $y\in N$ is fixed to $i$ if every normalized deletion other than the one at $y$ assigns it color $i$. In particular this holds when $y$ sees each of the three anchors other than $v_i$. Write $r(p)$ for the number of $i\ne k$ for which $p$ misses $v_i$ in $G$ and sees two distinct vertices fixed to $i$. Every such slot can be removed from its list. At least one of the two contacts stays fixed in each deletion.

Suppose also that the three spokes at $v_j$ are retained for some $j\ne k$. Take a set $Y$ of nonanchors missing $a$ in $G$, adjacent to all three other anchors in $G$ and to $v_j$ in $F$. Take $Z$ outside $N\cup\{a\}$ with every member seeing two distinct members of $Y$, at least one of which sees $u$. All these contacts are in $G$. Put $o(u)=|\{p\notin N\cup\{a\}: pu\notin E(G)\}|$. Then
$$
 2n+|Y|+|Z|+\sum_p r(p)
 \ \le\ 2c_F(a)+\sum_{i\ne k}c_G(v_i)+7+o(u).
$$
Indeed each member of $Y$ seeing $u$ must use the spare color. Every member of $Z$ therefore uses a main color or is counted in $o(u)$. When $|Y|\ge3$, each private edge supplied by deletion at the second center avoids $Z$. The vertices counted by $E$ or $o(u)$ cover every one of those edges. This pays for $|Y|+|Z|$ with no overlap. For $|Y|\le2$ the loss of two suffices. The correction is local. The unconditional upper coefficient in this project remains $0.3021$.

## Counting independent neighborhoods on the opposite shore

Let $G$ be six-chromatic and edge-critical. Use a narrow spanning subgraph $F\le G$ and a triangle $abc$ of $F$. Take disjoint sets $A,B$ outside this triangle. Vertices in $A$ see $b,c$ in $F$ and miss $a$ in $G$. Vertices in $B$ see $a,c$ in $F$ and miss $b$ in $G$. Use the [admissible reserves](#an-exact-missing-pair-bound-with-internal-matchings) $i,j$ at rate $\theta=r/d$. Write $k,\ell$ for the two minimum vertex cover sizes in the original graph. Let $q_A$ count the vertices of $A$ whose neighbors in $B$ form an independent set in $G$, and define $q_B$ symmetrically.

The new bound is
$$
 M_G(A,B)+2k\ell\ge \theta(i-k)(j-\ell)+kq_B+\ell q_A .
$$
Here $M_G$ counts missing pairs. Keep the earlier bound $M_G(A,B)\ge \theta ij$ as well. At full rate the new lower bound exceeds the old one whenever $k(q_B-j)+\ell(q_A-i)>k\ell$.

| Declaration | Contribution |
|---|---|
| [`Budget.Admissible.quiet_product`](Erdos917/BudgetQuietProduct.lean) | Only the residual product carries the factor $\theta$. Both internal cover matchings have unit weight. |
| [`Budget.CoverSupply.window_charged`](Erdos917/BudgetWindowRank.lean) | The rank calculation allows separate missing pairs under degree tests on just the independent sets. |
| [`Budget.quiet_step`](Erdos917/BudgetQuietStep.lean) | Remove one vertex of an independent set or a block of matched pairs. Each reduction preserves the inequality. |
| [`Budget.private_injection`](Erdos917/BudgetActiveCount.lean) | Rows that see an opposite edge have distinct representatives in the cover or among external vertices missing almost all these rows. |
| [`Budget.active_square`](Erdos917/BudgetActivePrice.lean) | If $t=\lvert A\rvert-q_A$, then $t^2\le M_G(X,A)+(k+1)t$. |
| [`Budget.Admissible.quiet_test`](Erdos917/BudgetQuietTest.lean) | At full rate one can eliminate both unknown counts and test a quadratic inequality on the retained graph. |

Here $X$ contains all vertices outside $A\cup\{a\}$ that are nonadjacent to $a$ in $G$. Define $Y$ for $B,b$ in the same way. With $J=M_F(X,A)+M_F(Y,B)$ and any nonnegative integers $u,v$, the last theorem gives

$$
\begin{aligned}
4uv\big((i-k)(j-\ell)+k|B|+\ell|A|\big)
 &\le 4uv\big(M_F(A,B)+2k\ell\big)+4u^2(J+|A|+|B|)\\
 &\quad +(v\ell+uk)^2+(vk+u\ell)^2 .
\end{aligned}
$$

For the proof, use the active count on each shore and expand $(2ut-v\ell-uk)^2\ge0$ and its counterpart. This is a finite local estimate. The unconditional asymptotic coefficient in this repository remains $0.3021$.

## Independent sets with prescribed edge charges

* [`Variation.independent_large`](Erdos917/VariationIndependent.lean) gives an independent set of size at least $a|V|/140$ under its edge, triangle and weight conditions, with $B\ge t(1+t)\log(1+t)$ in addition to the rate assumptions. [`Variation.compare`](Erdos917/VariationCompare.lean) bounds the cost of two opposite changes of vertex weights. [`Variation.necessary`](Erdos917/VariationLog.lean) gives the resulting selection bound using $u^2(1+\log u)$.
* [`Bias.independent_large`](Erdos917/BiasIndependent.lean) gives an independent set of size at least $a|V|/160$ under its hypotheses with $K=\exp(11000t^3)$ for $B=1000t$. [`Bias.necessary`](Erdos917/BiasLog.lean) uses it to prove the cubic logarithmic inequality for selections.
* [`Charge.independent`](Erdos917/ChargeIndependent.lean) gives an additive bound in terms of the weighted edge count and the ordered triangles with two or more charges. [`Charge.independent_large`](Erdos917/ChargeIndependent.lean) gives an independent set of size at least $a|V|/160$ under explicit size, edge and triangle inequalities. [ChargeMap](Erdos917/ChargeMap.lean) defines the charges and counts. [ChargeRates](Erdos917/ChargeRates.lean) supplies a choice of parameters for every positive number of classes.
* [`Selector.necessary`](Erdos917/SelectorLog.lean) bounds the size of a dense incidence table in terms of the maximum simultaneous selections and the number of conflict columns per pair. [`Selector.selection`](Erdos917/SelectorObstruction.lean) proves the finite bound at a prescribed sample size. [`Selector.rectangle`](Erdos917/SelectorRectangle.lean) applies it in both directions to a rectangle with bridge certificates.

## Checking the results

Use the versions fixed by [lean-toolchain](lean-toolchain) and [lakefile.toml](lakefile.toml). From the repository root run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[`Erdos917.lean`](Erdos917.lean) imports the integrated development. [`Audit.lean`](Audit.lean) lists the declarations whose axiom dependencies are printed. To inspect a statement and its dependencies after building, use a small Lean file such as

```lean
import Erdos917.Extremal3021

#check Erdos917.sixDensity_bounds_3021
#print axioms Erdos917.sixDensity_bounds_3021
```

The [README](README.md) contains a longer account of the individual modules and earlier bounds.
