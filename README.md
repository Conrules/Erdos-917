# Erdős problem 917(ii) in Lean 4

[Problem 917](https://www.erdosproblems.com/917) asks, in part, whether the maximum number of edges of an $n$-vertex six-critical graph is asymptotic to $n^2/4$. This repository proves partial results for the six-color problem.

**Start with the [guide to the main Lean theorems](THEOREMS.md).** It gives the hypotheses, conclusions and source locations of the principal results. The unconditional upper coefficient proved here is **0.3021**. Several sufficient conditions give the conjectured **0.25** for restricted families. Establishing 0.25 for all six-critical graphs remains the main gap in this development.

[A sufficient condition after vertex deletion](Erdos917/ColumnDelete.lean) lets $m_n$ denote the largest induced matching size after removing any $o(n)$ vertices. If $m_n^4\log\log n=o(n^2\log n)$, the upper bound is $1/4+o(1)$. [The guide](THEOREMS.md#the-fourth-power-condition-after-vertex-deletion) also explains what a counterexample would have to contain.

## The upper bound of 0.3021

For every $\varepsilon>0$ and all sufficiently large $n$, each six-critical graph $G$ of order $n$ satisfies

$$
|E(G)| < (0.3021+\varepsilon)n^2.
$$

[Density3021](Erdos917/Density3021.lean) proves this in `density_3021` for edge-critical graphs allowing isolated vertices and in `strict_density_3021` for graphs also satisfying vertex criticality. The bound leaves a gap of $0.0521$ to the target. No priority claim is made.

1. [Screened](Erdos917/Screened.lean) constructs a spanning subgraph $F$ after removing a vanishing proportion of all possible edges. Give each vertex cost $c_x=n-d_F(x)+4$.
2. If the total cost is below $0.3958n^2$, [Triangle776](Erdos917/Triangle776.lean) proves $c_a+c_b+c_c>\min_x c_x+0.776(n+2)$ for every triangle of $F$. This step uses the [first certificate](Erdos917/Cases778Total.lean).
3. [WitnessTransfer](Erdos917/WitnessTransfer.lean) uses that triangle inequality in the second stage. A greedy choice of anchors produces inequalities for degrees, matchings, and private witnesses. [Cases3958Total](Erdos917/Cases3958Total.lean) joins 2,715 proof modules covering 50,682 leaves. The resulting bound on total cost gives $2|E(F)|\le0.6042n^2+4n$ when $n\ge2{,}000{,}000$.
4. Adding back the deleted edges and absorbing the linear term yields the asymptotic upper bound for $G$.

## The extremal function

[SixMaximum](Erdos917/SixMaximum.lean) defines $f_6(n)$ with the vertex and edge conditions of [the formal problem statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/917.lean). The construction joins two odd cycles with orders differing by at most two. For odd $n$ it first constructs a graph on $n-5$ vertices, then uses an Ore composition with a six-clique to gain five vertices and fourteen edges. In particular $4 f_6(n)+6n\ge n^2+57$ for every $n\ge 11$.

[Extremal3021](Erdos917/Extremal3021.lean) proves `sixDensity_bounds_3021` for this function and `edgeDensity_bounds_3021` for the version allowing isolated vertices.

$$\frac14\le\liminf_{n\to\infty}\frac{f_6(n)}{n^2}\le\limsup_{n\to\infty}\frac{f_6(n)}{n^2}\le0.3021.$$

Theorem [`sixAsymptotic_iff`](Erdos917/Extremal.lean) reduces the conjectured asymptotic equivalence to the upper estimate with coefficient $1/4+\varepsilon$. [RunningMaximum](Erdos917/RunningMaximum.lean) proves that allowing isolated vertices gives exactly $\max_{m\le n} f_6(m)$. The asymptotic question is equivalent for these two conventions.

## The earlier bound of 0.30255

[Density30255](Erdos917/Density30255.lean) proves that for every $\varepsilon>0$ and every sufficiently large $n$, an edge-critical six-chromatic graph $G$ of order $n$ satisfies

$$|E(G)| < (0.30255+\varepsilon)n^2.$$

The declarations `density_30255` and `strict_density_30255` apply to the edge-critical formulation allowing isolated vertices and to the formulation also requiring vertex criticality, respectively. This proof uses a smaller certificate and a weaker triangle estimate.

The proof uses a single spanning subgraph $F$ of $G$. [UniformEdgeCost](Erdos917/UniformEdgeCost.lean) bounds common-neighborhood costs on original edges outside a small exceptional set. [Screened](Erdos917/Screened.lean) removes the exceptional incidences while preserving both omitted-color conditions.

[BatchPrice](Erdos917/BatchPrice.lean) charges both endpoints of private matchings. [ReserveTriangle](Erdos917/ReserveTriangle.lean) keeps the full excess of common neighbors separate from these charges. [JointBound](Erdos917/JointBound.lean) gives the weighted shared-color estimate with the smaller overlap term.

[TriangleGap](Erdos917/TriangleGap.lean) gives a uniform lower bound for the sum of costs on every retained triangle. [FanBound](Erdos917/FanBound.lean) applies it to edges between two vertex classes to obtain a bound on the total excess cost.

[ChainCost](Erdos917/ChainCost.lean) proves that for each retained four-clique, $12n \le 7\sum_i(n-d_F(v_i))+4d_0+48$, where $d_0$ counts vertices missing all four anchors. [ChainTriangle](Erdos917/ChainTriangle.lean) applies this to the common neighborhood of a triangle.

[Triangle769](Erdos917/Triangle769.lean) proves a uniform triangle gap of $0.769$ using a 679-leaf certificate. [CertifiedRate](Erdos917/CertifiedRate.lean) supplies this bound to the estimates for the greedy triangle. [IncidentPrice](Erdos917/IncidentPrice.lean) bounds the cost of internal edges by charging actual incidences. [RateSplit](Erdos917/RateSplit.lean) removes the matched endpoints before estimating the two exterior classes.

[TruncatedSum](Erdos917/TruncatedSum.lean) caps each internal degree by the actual number of missing pairs on the third shore. [RateFlow](Erdos917/RateFlow.lean) applies the bound to the vertices seeing just one anchor. [RateTransfer](Erdos917/RateTransfer.lean) converts the certificate on 29 linear and 732 quadratic inequalities into the bound for graphs.

[Cases3949Total](Erdos917/Cases3949Total.lean) joins 6,906 branches. The kernel checks the integer coefficients and squares using [WidePacket](Erdos917/WidePacket.lean).

## Earlier bounds

[Density303](Erdos917/Density303.lean) proves the bound of 0.303 with [1,198 branches](Erdos917/Cases3940Total.lean) and [RefinedProgram](Erdos917/RefinedProgram.lean).

[Density3035](Erdos917/Density3035.lean) proves the bound of 0.3035 using [1,205 branches](Erdos917/Cases3930Total.lean) and [ChainTransfer](Erdos917/ChainTransfer.lean).

[Density304](Erdos917/Density304.lean) proves the bound of 0.304 using [3,117 branches](Erdos917/Cases3920Total.lean) and [FanTransfer](Erdos917/FanTransfer.lean).

[Density3045](Erdos917/Density3045.lean) proves the bound of 0.3045 using [475 branches](Erdos917/Cases3910Total.lean) without the uniform triangle estimate.

[Density3050](Erdos917/Density3050.lean) proves the previous bound of 0.305 from a smaller set of constraints.

* [CoupledTrim](Erdos917/CoupledTrim.lean) retains a spanning graph $F$ at arbitrarily small quadratic cost. [CoupledCost](Erdos917/CoupledCost.lean) bounds the missing degrees around a retained four-clique.
* [ShoreInteractions](Erdos917/ShoreInteractions.lean) keeps the two directional bounds on missing pairs between the three shores. [ShiftedShore](Erdos917/ShiftedShore.lean) uses the overlap of the two opposite anchors to charge internal edges.
* [MarkedEdges](Erdos917/MarkedEdges.lean) bounds the number of edge deletions at one vertex by $2+\sum_v (|L_v|-2)_+$, where $L_v$ contains all colors at vertex $v$ in the normalized deletion colorings. [MarkedCost](Erdos917/MarkedCost.lean) applies this to four-cliques with five retained edges and to matchings in the original graph.
* [ContactCost](Erdos917/ContactCost.lean) counts the union of the neighborhoods of all common neighbors of the triangle. [CoverCap](Erdos917/CoverCap.lean) and [ShoreJoint](Erdos917/ShoreJoint.lean) constrain the number of internal edges.
* [SharedColor](Erdos917/SharedColor.lean) uses one coloring to put exterior witnesses from two shores in a single independent set. [SharedBound](Erdos917/SharedBound.lean) accounts for this set in the total missing degree.
* [FromTriangle](Erdos917/FromTriangle.lean) constructs the data for a greedy triangle. [ContactTransfer](Erdos917/ContactTransfer.lean) proves that these data satisfy every rule used by the scalar proof.
* [Cases3900Total](Erdos917/Cases3900Total.lean) joins 340 cases. Each case supplies integer weights and squares in Lean. [CheckedForms](Erdos917/CheckedForms.lean) controls the rounding error using proved bounds for the coefficients. The kernel checks all arithmetic without running an external solver. This gives $2|E(F)|\le 0.61n^2+4n$.
* [Density3075](Erdos917/Density3075.lean) proves 0.3075 using the marked deletion count and 122 cases.
* [Density3100](Erdos917/Density3100.lean) proves the earlier 0.31 bound without the marked deletion estimate.
* [Density3159](Erdos917/Density3159.lean) gives the earlier coefficient 0.3159 via a shorter cubic argument.

## An earlier bound of 80/243

[Density80](Erdos917/Density80.lean) proves that for every $\varepsilon>0$, every sufficiently large six-critical graph satisfies

$$|E(G)| < (80/243 + \varepsilon)n^2.$$

The coefficient is approximately $0.3292181$. The proof allows isolated vertices. The declarations `density_80_243` and `strict_density_80_243` cover edge criticality and the stronger formulation with vertex criticality, respectively.

1. [Additive](Erdos917/Additive.lean) combines an independent-set rank bound with two disjoint counts from matchings. For any two shores of an anchor triangle this forces a product of missing pairs.
2. [EdgeLoss](Erdos917/EdgeLoss.lean) sums over triangles containing the same edge. In the common neighborhood the two overlap sums are reduced by a shared set of missing pairs between the exclusive neighborhoods.
3. [Exchange](Erdos917/Exchange.lean) tracks the exact squared-difference correction when the weight in an overlap count moves from an endpoint to a common nonneighbor.
4. [WeightedBudget](Erdos917/WeightedBudget.lean) combines this identity with the reciprocal inequalities and rational polynomial certificates. For $N=n+2$ the retained graph satisfies $2|E(F)|\le (160/243)N^2+0.35 N$.

## An earlier bound below one third

[StrictThird](Erdos917/StrictThird.lean) proves that for every $\varepsilon>0$, every sufficiently large six-critical graph has fewer than $(0.33295+\varepsilon)n^2$ edges. This holds even with isolated vertices. The proof uses edge criticality alone.

* [TriangleLoss](Erdos917/TriangleLoss.lean) associates three shores to a triangle. Two shores give matching answers to a vertex cover test. Either their cover sizes or their large independent sets force many missing pairs.
* [Score](Erdos917/Score.lean) controls degree deviations and the total number of incidences between edges and their common nonneighbors.
* [Choice](Erdos917/Choice.lean) and [Forbid](Erdos917/Forbid.lean) extract a triangle where two of the three anchors cannot pay the required cost. The final bound on the retained subgraph is $2|E(F)|<0.6659(n+2)^2$ for $n+2\ge 10000$.

## Common neighborhoods

Given a six-critical graph $G$ on $n$ vertices, [narrowApproximation](Erdos917/NarrowTrim.lean) removes at most $o(n^2)$ edges and leaves a spanning subgraph $F$. For every edge $ab$ of $F$ and every subset $T$ of vertices, [Narrow.local_reciprocal](Erdos917/LocalCost.lean) gives

$$
\sum_{x\in T\cap N_F(a)\cap N_F(b)}
\frac{1}{\min\{n-d_G(x)+2,\;2(|T|-d_G(x,T))+1\}}\le 1.
$$

Here $d_G(x,T)$ counts neighbors of $x$ in $T$. The same $F$ works for all choices of $ab$ and $T$.

The [finite density identity](Erdos917/Slack.lean) then gives $3|E(F)|\le n(n+1)$. Restoring the removed edges yields a preliminary [global upper bound](Erdos917/Third.lean) of $(1/3+o(1))n^2$, including for edge-critical graphs with isolated vertices. This is weaker than the conjectured quarter bound.

## Rectangle bound

Let a bipartite graph have shore sizes $a,b$ and $l,r$ witness sets on those shores. An edge is certified if it is a bridge in the rectangle induced by some pair of witness sets. Write $M$ for the number of missing pairs and $m$ for the number of uncertified edges. A set of points is private if each of its points is singled out by a witness set meeting it in just that point. Let $u,v$ bound the private set sizes on the two shores.

For every positive integer $k$, [rectangleBound](Erdos917/Rectangle.lean) proves

$$
\frac{a^2}{a+l}\frac{b^2}{b+r}
\le M + m + 2k(ub+av) + \frac{2ab}{k}.
$$

An empty shore contributes zero. This is a local estimate. A global extremal bound still requires control of the witness sets and of how the rectangles fit together.

When every edge is certified, [nullity_product](Erdos917/Nullity.lean) gives a second bound without private sets. If $P,Q$ are the two witness incidence matrices with points indexing columns, then

$$
M\;\ge\;\dim\ker P\cdot\dim\ker Q\;\ge\;(a-l)_+(b-r)_+.
$$

The proof works over the rationals. A matrix with all columns in $\ker P$ and all rows in $\ker Q$ is determined by its entries on the missing pairs. Subtracting two matrices with those entries identical gives zero flow across the cut isolating each certified edge.

## A counterexample to an auxiliary hypothesis

[TriangleTest](Erdos917/TriangleTest.lean) disproves the [ordered triangle hypothesis R3.H1](https://github.com/lefttosolve2/open-math-agents/blob/efa65011918a30565e3afcf9e2b2f982f4db8e89/reductions/Erdos917.erdos_917.parts.ii.R3.lean#L31-L46). The construction uses a square grid, two other vertex sets, and five path constraints. Taking a minimal obstruction preserves every edge between distinct parts. Both vertex and edge deletions lower the chromatic number.

For $t\ge 1$ the order is between $1024t^2$ and $1824t^2$. In a family of ordered triangles with color pattern $(1,2,0,0,2,1)$, every pair of positions has at least $32t^2$ completions. The sum of the first two degrees is at least $2048t^2$ throughout. Thus the proposed test fails for $\delta=1/128$.

The stronger result [robustTriangleCounterexample](Erdos917/AllColors.lean) fixes the graph first and works for every subsequent choice of the coloring and deletion maps. The tolerance in this version is $10^{-9}$. The same graphs also disprove a [proposed induced minimum-degree bound](Erdos917/Inside.lean).

The conditional implication proved in R3 remains valid. These graphs address the extra local hypothesis and do not refute the original edge-density conjecture.

## Checked results

<details>
<summary>Browse the earlier Lean modules and their statements</summary>

* [Critical](Erdos917/Critical.lean) works with mathlib's `SimpleGraph`. For a graph of chromatic number $k+1$ whose every edge deletion is $k$-colorable, every such coloring identifies the deleted endpoints. Each endpoint has a neighbor of every color in the original graph. The module also assembles the witnesses simultaneously for all ordered edges. The definition permits isolated vertices.
* [Bridge](Erdos917/Bridge.lean) derives a bridge in a bipartite trace graph from an anchor triangle and six-criticality. A cut certificate excludes alternating bypasses of arbitrary length, including four-cycles.
* [BridgeCount](Erdos917/BridgeCount.lean) proves a finite bound by linear algebra over $\mathbb Q$. With one representative per witness set, the number of certified targets avoiding their two representatives is at most the sum of three counts of missing cross pairs. Repeated representatives are allowed.
* [Private](Erdos917/Private.lean) gives a deterministic selection lemma. If every private set has size at most $\mu$, at most $2k\mu$ points of any finite set can belong to a trace of size less than $k$.
* [Balanced](Erdos917/Balanced.lean) constructs simultaneous lists of distinct representatives by minimizing the sum of squared loads. It proves a one-step exchange bound and a support bound at every load threshold.
* [Multiplicity](Erdos917/Multiplicity.lean) counts missing pairs on augmented shores. The exact count factors over two independent sample indices.
* [Sampling](Erdos917/Sampling.lean) averages the bridge bound over $k$ representatives per row. At most $2k$ of the $k^2$ choices can collide with a fixed target.
* [Active](Erdos917/Active.lean) shows how to restrict certificates and representative lists to any prescribed pair of load levels.
* [Layer](Erdos917/Layer.lean) bounds the product of the sizes of two level sets by a weighted count of missing pairs with an explicit error term.
* [Average](Erdos917/Average.lean) implements a finite threshold average and derives a lower bound for the sum of retention probabilities by Cauchy–Schwarz.
* [Integrate](Erdos917/Integrate.lean) sums the two-threshold inequalities by finite telescoping. The load of every missing pair cancels up to the one-step shift.
* [Product](Erdos917/Product.lean) combines the estimates in the finite product theorem `finiteProduct`. It works for empty shores and arbitrary numbers of uncovered edges.
* [Blocks](Erdos917/Blocks.lean) balances repeated families of rows, then uses only one copy per row in each application of the bridge count.
* [Replicated](Erdos917/Replicated.lean) shows that replication preserves the normalized error term in the layer bound.
* [Capacity](Erdos917/Capacity.lean) removes the shift by an Archimedean argument.
* [Rectangle](Erdos917/Rectangle.lean) proves the unshifted product inequality `rectangleBound` and its local quarter bound `quarterRectangle`. The latter concerns missing cross pairs in a certified rectangle.
* [Matching](Erdos917/Matching.lean) bounds the size of a private set of neighborhood traces by $k(k-1)$ times the maximum induced matching size in a $k$-colorable graph.
* [Anchors](Erdos917/Anchors.lean) applies the rectangle theorem to two shores attached to a triangle in a six-critical graph. Each family uses only the potential blockers for that shore.
* [Independent](Erdos917/Independent.lean) improves the private set bound from $30m$ to $5m$ on independent shores when induced matchings have at most $m$ edges.
* [Uniform](Erdos917/Uniform.lean) proves a uniform small-error version on independent anchored shores when the induced matching number is sublinear.
* [PathTest](Erdos917/PathTest.lean) implements a finite disjunction with an alternating path, with explicit colorings in both directions.
* [Scheme](Erdos917/Scheme.lean) defines a graph from a family of deletion maps and recovers the allowed vertex colors via a common palette.
* [Tests](Erdos917/Tests.lean) adds path constraints to a deletion scheme, preserves the designated edges and counts the resulting vertices.
* [Grid](Erdos917/Grid.lean) specifies a grid and two additional parts with explicit color maps for every deletion of a cross edge.
* [GridTests](Erdos917/GridTests.lean) uses five paths to make the graph non-five-colorable while retaining all the designated deletion maps.
* [Core](Erdos917/Core.lean) extracts an edge-minimal obstruction, removes isolated vertices and proves strict criticality for both vertex and edge deletions.
* [GridCore](Erdos917/GridCore.lean) preserves the complete tripartite subgraph and the specified deletion maps when passing to a strict critical core.
* [TripleColors](Erdos917/TripleColors.lean) gives a single six-coloring and simultaneous deletion maps with prescribed values on opposite vertices.
* [Fibers](Erdos917/Fibers.lean) counts all three fibers of the ordered triangle family and gives two degree lower bounds.
* [Family](Erdos917/Family.lean) constructs an unbounded family of strict six-critical graphs with explicit sizes of the three parts.
* [TriangleTest](Erdos917/TriangleTest.lean) proves `triangleCounterexample` for arbitrarily large orders and `not_orderedTriangleHypothesis`.
* [Inside](Erdos917/Inside.lean) disproves the [induced low-degree proposal R2.H1.R1.H2](https://github.com/lefttosolve2/open-math-agents/pull/280409/files) by taking a balanced subset of the three parts.
* [Prune](Erdos917/Prune.lean) maximizes a finite-set score to obtain a single color class with large fibers for several projections at once.
* [AllColors](Erdos917/AllColors.lean) strengthens the ordered triangle counterexample to arbitrary choices of the coloring and deletion maps, with tolerance $10^{-9}$.
* [Packing](Erdos917/Packing.lean) uses mathlib's triangle removal lemma to bound the total size of a packing of induced matchings in two copies of a relation.
* [Trim](Erdos917/Trim.lean) maximizes a packing with one index per vertex. Removing its pairs controls private incidences for every subset simultaneously.
* [Pinning](Erdos917/Pinning.lean) proves that three frequent colors and a surviving fourth color force many triples with a private witness.
* [PinCount](Erdos917/PinCount.lean) double-counts these triples to bound the number of exceptional oriented targets.
* [Narrow](Erdos917/Narrow.lean) cuts off rare color classes at centers with two or fewer frequent colors.
* [NarrowTrim](Erdos917/NarrowTrim.lean) produces one spanning subgraph simultaneously controlling every retained edge and all deletion maps, at an arbitrarily small quadratic loss.
* [Common](Erdos917/Common.lean) gives the independent or two-color alternatives on every common neighborhood of a retained edge.
* [Linked](Erdos917/Linked.lean) proves that two vertices cannot each separate the other from an observer.
* [Blockers](Erdos917/Blockers.lean) proves that distinct vertices on one side require distinct blockers, including at cut vertices.
* [Lack](Erdos917/Lack.lean) gives the corresponding pointwise nonneighbor count.
* [SideSum](Erdos917/SideSum.lean) bounds the reciprocal mass of each bipartite component by its relative size.
* [Reciprocal](Erdos917/Reciprocal.lean) removes the bipartiteness assumption by combining the inequalities for all one-point deletions.
* [LocalCost](Erdos917/LocalCost.lean) proves the reciprocal bound using both global and local missing degrees.
* [PairSum](Erdos917/PairSum.lean) uses reversal of ordered pairs to estimate sums of weight ratios.
* [ArcCount](Erdos917/ArcCount.lean) relates oriented edges to the usual graph edge count and sums inequalities over all orientations.
* [Mass](Erdos917/Mass.lean) converts a reciprocal bound on links into endpoint inequalities.
* [Slack](Erdos917/Slack.lean) decomposes the density gap into three nonnegative terms.
* [Third](Erdos917/Third.lean) proves a preliminary one-third bound under edge criticality alone and specializes it to the vertex-and-edge formulation.
* [Flow](Erdos917/Flow.lean) shows that a matrix with zero row and column sums in a box vanishes on each bridge of its support there.
* [Nullity](Erdos917/Nullity.lean) bounds the product of the two witness nullities by the number of missing cross pairs.
* [Holes](Erdos917/Holes.lean) applies the rank bound to independent shores, with no assumption on induced matching size.
* [Cover](Erdos917/Cover.lean) uses either the two cover numbers or their independent complements to force missing cross pairs.
* [Shore](Erdos917/Shore.lean) counts pair overlaps and attaches three disjoint shores to a retained triangle.
* [TriangleLoss](Erdos917/TriangleLoss.lean) forces a product loss at two of the three anchors, with arbitrary admissible thresholds.
* [Deviation](Erdos917/Deviation.lean) bounds the total degree deviation and edge error together.
* [Overlap](Erdos917/Overlap.lean) counts the same edge and common nonneighbor in two orders, with arbitrary weights.
* [Score](Erdos917/Score.lean) charges the unweighted overlaps and degree deviation to the density deficit.
* [Select](Erdos917/Select.lean) gives the averaging inequalities for choosing the next neighbor and the third vertex.
* [Tangent](Erdos917/Tangent.lean) uses rational tangents to estimate shifted missing degrees from the score.
* [Forbid](Erdos917/Forbid.lean) rules out a retained graph with at least 0.6659 times the shifted order squared in oriented edges.
* [StrictThird](Erdos917/StrictThird.lean) restores removed edges to obtain a fixed gap below one third for the original graph.
* [Probe](Erdos917/Probe.lean) proves matrix recovery for arbitrary weighted systems of row and column constraints.
* [Pivot](Erdos917/Pivot.lean) recovers marked missing entries using a maximum absolute value argument on both shores simultaneously.
* [Marked](Erdos917/Marked.lean) adds the count of recoverable entries to a product rank lower bound.
* [Forced](Erdos917/Forced.lean) forces the colors of vertices seeing an edge on the other shore, with only one-endpoint narrowing.
* [CoverMatch](Erdos917/CoverMatch.lean) matches each member of a minimum cover to a distinct vertex of the independent complement.
* [Preferred](Erdos917/Preferred.lean) uses a single exchange to force external private witnesses for unmatched active vertices.
* [Charge](Erdos917/Charge.lean) allows specified missing pairs both outside and inside the two independent sets to be charged separately.
* [Quiet](Erdos917/Quiet.lean) counts how many vertices see no edge on the opposite shore.
* [Bills](Erdos917/Bills.lean) selects disjoint missing pairs from two cover matchings.
* [Additive](Erdos917/Additive.lean) adds the two matching counts to the rank product, using only rational weights.
* [Wing](Erdos917/Wing.lean) separates the cost of an edge's two exclusive neighborhoods from the common-neighbor sum.
* [WingLinear](Erdos917/WingLinear.lean) sums the triangle constraints over all possible third vertices of a fixed edge.
* [EdgeLoss](Erdos917/EdgeLoss.lean) derives a two-vertex product obstruction and linear lower supports.
* [Exchange](Erdos917/Exchange.lean) computes the exact cost of changing the order of counting in a degree-weighted overlap sum.
* [PairedGap](Erdos917/PairedGap.lean) controls squared degree differences on nonedges by ratios and deviations.
* [Joint](Erdos917/Joint.lean) retains both edge and nonedge errors with coefficient three halves.
* [DistanceCost](Erdos917/DistanceCost.lean) certifies a piecewise linear penalty by polynomial inequalities.
* [Endpoint](Erdos917/Endpoint.lean) sums the edge constraints with penalties at both endpoints.
* [WeightedBudget](Erdos917/WeightedBudget.lean) deduces a finite upper bound for the number of retained arcs.
* [Density80](Erdos917/Density80.lean) proves the asymptotic upper bound with coefficient 80/243.
* [Frame](Erdos917/Frame.lean) fixes the colors at a four-clique when at least two anchors retain all three incident clique edges.
* [Cells](Erdos917/Cells.lean) selects private neighbors for vertices seeing all but one anchor.
* [FrameCapacity](Erdos917/FrameCapacity.lean) bounds the number of missing labels that a single vertex can serve.
* [FramePoint](Erdos917/FramePoint.lean) charges each vertex according to its list of missing anchors.
* [FrameDegree](Erdos917/FrameDegree.lean) bounds the missing degree sum for a clique with five or six retained edges.
* [Lock](Erdos917/Lock.lean) forces one of the two missing labels when the vertex sees a large cell of the other label.
* [LockStable](Erdos917/LockStable.lean) uses a third deletion to rule out an edge between vertices forced to the same label.
* [Spare](Erdos917/Spare.lean) gives private neighbors for these additional targets.
* [Ports](Erdos917/Ports.lean) shows that a fixed witness can be private at no more than two centers per forced label.
* [Relay](Erdos917/Relay.lean) counts the second witnesses at both centers simultaneously.
* [SecondCost](Erdos917/SecondCost.lean) proves a missing degree sum of at least (8n − 44)/5 on every retained four-clique.
* [GreedyCubic](Erdos917/GreedyCubic.lean) gives the cubic certificate and the square eliminating the common-neighborhood size.
* [GreedyAlgebra](Erdos917/GreedyAlgebra.lean) proves the scalar estimate for the three ordered costs.
* [Triple](Erdos917/Triple.lean) specializes the four-clique bound to common neighbors and edges inside a shore.
* [Touch](Erdos917/Touch.lean) charges each vertex seeing the triple common neighborhood to a different private neighbor.
* [Threshold](Erdos917/Threshold.lean) gives uniform missing-pair estimates including shores of size at most two.
* [Internal](Erdos917/Internal.lean) pays for the internal edges using the excess over the reference degree.
* [ThreeShores](Erdos917/ThreeShores.lean) counts the missing incidences at the three anchors.
* [ShoreCost](Erdos917/ShoreCost.lean) uses the same four-clique excess to charge each of the three shores.
* [GreedyPair](Erdos917/GreedyPair.lean) obtains the first two minimizing vertices from a small total missing degree.
* [Density31851](Erdos917/Density31851.lean) proves the general upper bound with coefficient 0.31851.
* [CommonDegree](Erdos917/CommonDegree.lean) bounds the size of a triangle's common neighborhood by the original missing degree of each member, using private neighbors.
* [ExcessDegree](Erdos917/ExcessDegree.lean) distributes the excess at each vertex over its incident internal edges and uses the opposite endpoint's cost.
* [ShoreDegree](Erdos917/ShoreDegree.lean) applies this redistribution to the shores of a triangle, improving the payment factor when the four-clique excess is small.
* [OutsideRows](Erdos917/OutsideRows.lean) bounds the number of nonedges to external private witnesses in terms of an arbitrary vertex cover.
* [Exterior](Erdos917/Exterior.lean) combines nonedges towards the triple common neighborhood with those to private witnesses outside the shores.
* [ExteriorCubic](Erdos917/ExteriorCubic.lean) provides an exact rational cubic certificate for the bound using external witnesses.
* [ExteriorAlgebra](Erdos917/ExteriorAlgebra.lean) deduces the scalar lower bound 0.3644 on the normalized shifted cost.
* [CostTransfer](Erdos917/CostTransfer.lean) transfers bounds on the cost of a greedy triangle to general critical graphs.
* [Density3178](Erdos917/Density3178.lean) proves the unconditional asymptotic upper bound 0.3178, including the formulation allowing isolated vertices.
* [FixedBridges](Erdos917/FixedBridges.lean) counts every bridge of a fixed bipartite relation by potential differences on its vertices.
* [SamplePair](Erdos917/SamplePair.lean) uses two triples of sampled neighbors and an ordering of the vertices to build a bridge in a fixed relation.
* [Collision](Erdos917/Collision.lean) bounds the number of edges admitting three common frequent colors by $2n^7/k^6$ for a frequency threshold $k>0$.
* [HeavyRows](Erdos917/HeavyRows.lean) keeps a representative of every frequent color after the first removal step at all but a controlled set of centers.
* [Coupled](Erdos917/Coupled.lean) obtains distinct omitted colors for a deletion map when both retained neighborhoods are non-bipartite in the original graph.
* [CoupledBuild](Erdos917/CoupledBuild.lean) constructs the simultaneous spanning subgraph by removing five exceptional sets.
* [CoupledTrim](Erdos917/CoupledTrim.lean) proves the stronger uniform approximation theorem with different omitted colors at opposite non-bipartite ends.
* [FourColors](Erdos917/FourColors.lean) uses the two omitted colors and the two unchanged anchor colors as four representatives.
* [AnchorLists](Erdos917/AnchorLists.lean) produces list colorings on the union of neighborhoods of the two anchors. It determines all visible locked vertices.
* [UsedSpare](Erdos917/UsedSpare.lean) counts a spare label only when some center can use it to witness a locked vertex.
* [SpareLimit](Erdos917/SpareLimit.lean) finds a label that cannot have been used for either of two successive private-neighbor assignments.
* [CoupledCost](Erdos917/CoupledCost.lean) proves $5n\le 3\sum_i (n-d_F(v_i))+z+24$ on each retained four-clique, where $z$ counts vertices missing all four anchors.
* [CoupledTriangle](Erdos917/CoupledTriangle.lean) bounds the correction by the number of vertices missing all three anchors and credits them in the total shore size.
* [CoupledCubic](Erdos917/CoupledCubic.lean) gives the exact cubic certificate, using a linear change of variables to eliminate two mixed cubic terms.
* [CoupledBoundary](Erdos917/CoupledBoundary.lean) settles the cases in which the substitution for the common neighborhood could lose its sign.
* [CoupledAlgebra](Erdos917/CoupledAlgebra.lean) eliminates the all-missing correction by subtracting half its size from the common-neighborhood size.
* [CoupledTransfer](Erdos917/CoupledTransfer.lean) transfers cost bounds that depend on the two-endpoint palette property to all six-critical graphs.
* [Density3159](Erdos917/Density3159.lean) proves the unconditional asymptotic upper bound 0.3159, including the formulation allowing isolated vertices.
* [ShoreData](Erdos917/ShoreData.lean) combines a cover size, a rank term and a bound on independent targets in a single shore.
* [ShoreInteractions](Erdos917/ShoreInteractions.lean) keeps both directions of the matching and rank estimates on pairs of shores.
* [TriangleCounts](Erdos917/TriangleCounts.lean) gives exact pair, shore and triple counts with the size parameter shifted by two.
* [ShiftedShore](Erdos917/ShiftedShore.lean) keeps the pair overlap in the cost of internal edges and combines the external and common-neighborhood charges.
* [ShiftedGreedy](Erdos917/ShiftedGreedy.lean) recovers the contribution from the overlap of the first two greedy anchors.
* [Radix](Erdos917/Radix.lean) proves how to test the high bits of non-overlapping integer digits.
* [RadixBound](Erdos917/RadixBound.lean) bounds every coefficient and the resulting error on bounded real assignments.
* [RadixLinear](Erdos917/RadixLinear.lean) checks representations of linear combinations by sums of tagged coefficients.
* [RadixProduct](Erdos917/RadixProduct.lean) proves the product rule, conditional on compatibility for every pair of variable tags.
* [QuadraticSlots](Erdos917/QuadraticSlots.lean) checks all ordered pairs of the seventeen marks and supplies seven additional slots for auxiliary variables.
* [CheckedForms](Erdos917/CheckedForms.lean) connects the integer check on a residual to a bound on the real-valued objective.
* [QuadraticPacket](Erdos917/QuadraticPacket.lean) checks integer combinations of quadratic inequalities, products of nonnegative linear forms and squares.
* [ShoreProgram](Erdos917/ShoreProgram.lean) defines the finite constraints and verifies the rules for splitting on either a payment ratio or a linear form.
* [Cases3800Part01](Erdos917/Cases3800Part01.lean) checks leaves 0 through 16 of the quadratic certificate.
* [Cases3800Part02](Erdos917/Cases3800Part02.lean) checks leaves 17 through 37 of the quadratic certificate.
* [Cases3800Part03](Erdos917/Cases3800Part03.lean) checks leaves 38 through 51 of the quadratic certificate.
* [Cases3800Part04](Erdos917/Cases3800Part04.lean) checks leaves 52 through 58 of the quadratic certificate.
* [Cases3800Part05](Erdos917/Cases3800Part05.lean) checks leaves 59 through 82 of the quadratic certificate.
* [Cases3800Part06](Erdos917/Cases3800Part06.lean) checks leaves 83 through 85 of the quadratic certificate.
* [Cases3800Part07](Erdos917/Cases3800Part07.lean) checks leaves 86 through 103 of the quadratic certificate.
* [Cases3800Part08](Erdos917/Cases3800Part08.lean) checks leaves 104 through 105 of the quadratic certificate.
* [Cases3800Total](Erdos917/Cases3800Total.lean) assembles the 106 leaves into the scalar inequality at 0.38.
* [RealAccounts](Erdos917/RealAccounts.lean) specifies the numerical data and proves the implication for rational test points.
* [GraphAccounts](Erdos917/GraphAccounts.lean) supplies the single-shore and pair inequalities in the scalar formulation.
* [BoundedAccounts](Erdos917/BoundedAccounts.lean) checks the ranges of all 24 quantities used by the residual estimate.
* [AccountEntries](Erdos917/AccountEntries.lean) identifies the program variables and proves its conditional payment rule.
* [ProgramTransfer](Erdos917/ProgramTransfer.lean) transfers a bound from the quadratic system to the finite retained graph.
* [Density3100](Erdos917/Density3100.lean) proves the asymptotic upper bound of 0.31 for six-critical graphs.
* [Propagation](Erdos917/Propagation.lean) solves the finite rational transfer equations and characterizes positive support.
* [ColorRows](Erdos917/ColorRows.lean) recovers a missing color row at every vertex by the homogeneous transfer equations.
* [ObservedRows](Erdos917/ObservedRows.lean) bounds the number of privately marked colorings by the dimension of their observed rows.
* [MarkedEdges](Erdos917/MarkedEdges.lean) bounds deletions at one vertex by two plus the sum of the list sizes in excess of two. The proof splices two edge-deletion colorings.
* [CenterLists](Erdos917/CenterLists.lean) normalizes the four anchor colors and applies the marked deletion bound at a retained center.
* [MarkedCost](Erdos917/MarkedCost.lean) charges a matching of original edges using the two surviving centers of each four-clique.
* [MarkedProgram](Erdos917/MarkedProgram.lean) adds a common-neighbor bound and three matching bounds to the quadratic system.
* [MarkedTransfer](Erdos917/MarkedTransfer.lean) derives all marked rows from a greedy triangle and recovers the finite cost estimate.
* [Cases3850Part01](Erdos917/Cases3850Part01.lean) checks leaves 0 through 7 of the quadratic certificate.
* [Cases3850Part02](Erdos917/Cases3850Part02.lean) checks leaves 8 through 27 of the quadratic certificate.
* [Cases3850Part03](Erdos917/Cases3850Part03.lean) checks leaves 28 through 48 of the quadratic certificate.
* [Cases3850Part04](Erdos917/Cases3850Part04.lean) checks leaves 49 through 56 of the quadratic certificate.
* [Cases3850Part05](Erdos917/Cases3850Part05.lean) checks leaves 57 through 81 of the quadratic certificate.
* [Cases3850Part06](Erdos917/Cases3850Part06.lean) checks leaves 82 through 103 of the quadratic certificate.
* [Cases3850Part07](Erdos917/Cases3850Part07.lean) checks leaves 104 through 114 of the quadratic certificate.
* [Cases3850Part08](Erdos917/Cases3850Part08.lean) checks leaves 115 through 121 of the quadratic certificate.
* [Density3075](Erdos917/Density3075.lean) proves the upper bound with coefficient 0.3075 for both criticality conventions.
* [Contact](Erdos917/Contact.lean) counts all original neighbors of a triple common set, including private witnesses on discarded edges.
* [ContactColors](Erdos917/ContactColors.lean) uses one deletion coloring to exclude a contact serving two opposite shores.
* [ContactService](Erdos917/ContactService.lean) counts the exterior witnesses of the reached part of each shore.
* [ContactPoint](Erdos917/ContactPoint.lean) charges the union of the three contact neighborhoods according to the visible anchors.
* [ContactCost](Erdos917/ContactCost.lean) bounds the cost of every triple common neighbor in two ways using original edges.
* [InternalRows](Erdos917/InternalRows.lean) measures the loss of internal degree due to a witness in the cover.
* [JointPayment](Erdos917/JointPayment.lean) pays for the squares of the independent set and of the targets jointly.
* [ShoreJoint](Erdos917/ShoreJoint.lean) deducts the internal degree loss from the demand bound.
* [CoverDegree](Erdos917/CoverDegree.lean) matches a retained cover to observers with enough missing degree.
* [CoverCap](Erdos917/CoverCap.lean) extends the cover bound to shores of size at most two.
* [Assigned](Erdos917/Assigned.lean) selects the private witnesses seen by the opposite anchor.
* [SharedCount](Erdos917/SharedCount.lean) counts both selected sets inside the neighborhood union.
* [SharedGroup](Erdos917/SharedGroup.lean) counts missing neighbors in the two sets and the third reached shore.
* [SharedBudget](Erdos917/SharedBudget.lean) preserves both exterior excesses in the nested greedy estimate.
* [SharedQuadratic](Erdos917/SharedQuadratic.lean) eliminates the size of the two exterior sets using a square.
* [SharedBound](Erdos917/SharedBound.lean) supplies the shared-color inequality at a cheapest common neighbor.
* [ContactProgram](Erdos917/ContactProgram.lean) specifies the additional nine rows used in the 0.305 bound.
* [ContactTransfer](Erdos917/ContactTransfer.lean) proves that one choice of the shore parameters satisfies all nine rows simultaneously.
* [Density3050](Erdos917/Density3050.lean) proves the asymptotic coefficient 0.305 for the two criticality conventions.
* [PrivateUnion](Erdos917/PrivateUnion.lean) uses distinct private neighbors to count the intersection of two independent sets a second time.
* [CoverSum](Erdos917/CoverSum.lean) decomposes the oriented edge count using the minimum cover and bounds the sum of the two degrees.
* [ObserverCost](Erdos917/ObserverCost.lean) sums the tangent estimate over the cover, including the empty case.
* [Unmatched](Erdos917/Unmatched.lean) reserves the charge on matched pairs before counting the unmatched part of an independent set.
* [UnmatchedCharge](Erdos917/UnmatchedCharge.lean) charges unmatched observers of a retained edge using their private neighbors.
* [DegreeEstimates](Erdos917/DegreeEstimates.lean) gives two quadratic upper bounds for the demand of a shore at every nonnegative slope.
* [IdleRows](Erdos917/IdleRows.lean) counts missing pairs to exterior vertices that see no reached targets, separately from private witnesses.
* [IdlePrice](Erdos917/IdlePrice.lean) bounds both factors of the exterior rectangle at the same common neighbor.
* [VariableExterior](Erdos917/VariableExterior.lean) keeps one internal arc allowance valid for every exterior payment, including on small shores.
* [ContactLoss](Erdos917/ContactLoss.lean) bounds the two total losses across all three shores.
* [RectanglePrice](Erdos917/RectanglePrice.lean) charges the two losses with independent prices and keeps the lost common neighbors in the shore inequality.
* [LossSide](Erdos917/LossSide.lean) retains the internal arc count and both losses in the quadratic shore constraints.
* [LossBounds](Erdos917/LossBounds.lean) keeps the number of retained arcs in the edge ratio rule.
* [CombinedLoss](Erdos917/CombinedLoss.lean) accounts for all three pairs of losses in the same greedy triangle.
* [WideForms](Erdos917/WideForms.lean) extends the checked encoding to sixteen auxiliary quantities by padding the existing forms.
* [WidePacket](Erdos917/WidePacket.lean) checks integer certificates and ratio branches with separate arc variables.
* [WideAccounts](Erdos917/WideAccounts.lean) bounds the new coordinates using half the square of the largest anchor cost.
* [WideProgram](Erdos917/WideProgram.lean) specifies the new rows for arbitrary lists of rational rectangle prices and integral degree parameters.
* [WideSide](Erdos917/WideSide.lean) proves all rows for a single shore, including the rational prices.
* [WideTransfer](Erdos917/WideTransfer.lean) transfers any verified certificate for the enlarged system to a cost bound for greedy triangles.
* [EdgePins](Erdos917/EdgePins.lean) turns a failed two-color restriction on an original edge into private incidences. The second endpoints may repeat.
* [EdgePinCount](Erdos917/EdgePinCount.lean) counts the incidences at all deletion points and ordered edges of the common neighborhoods.
* [EdgeDeficit](Erdos917/EdgeDeficit.lean) shows that a large deficit forces both many internal edges and many lost vertices.
* [SparseFamilies](Erdos917/SparseFamilies.lean) bounds the number of exceptional edges indexed on one side of an arbitrary cut.
* [UniformEdgeCost](Erdos917/UniformEdgeCost.lean) places both endpoints of every exceptional edge inside one small set. The estimate holds on original edges regardless of the later trimming.
* [Screened](Erdos917/Screened.lean) removes the exceptional incidences while preserving the two omitted colors.
* [LinkCap](Erdos917/LinkCap.lean) bounds the retained common neighborhood of every original edge in terms of the minimum shifted missing degree.
* [SparseSubsets](Erdos917/SparseSubsets.lean) counts ordered missing pairs in a subset and in a subset seen by a single vertex.
* [PrivateBatch](Erdos917/PrivateBatch.lean) selects distinct external witnesses and keeps their matched targets.
* [BatchPrice](Erdos917/BatchPrice.lean) counts common nonneighbors on both sides of a private matching of original edges.
* [ResidualCost](Erdos917/ResidualCost.lean) splits the greedy count point by point and retains the finite shifts.
* [ExteriorFree](Erdos917/ExteriorFree.lean) separates the three shore costs and the full excess at common neighbors.
* [PrivateReserve](Erdos917/PrivateReserve.lean) pays the external matching from the remaining vertices. It includes a separate check for shores of size at most two.
* [ReserveData](Erdos917/ReserveData.lean) specifies the common reserve and verifies the three choices of shore.
* [ReserveTriangle](Erdos917/ReserveTriangle.lean) realizes the three matching estimates with the same common reserve.
* [ReserveProgram](Erdos917/ReserveProgram.lean) gives fifteen additional rows by combining the three matching estimates with five bounds on the reserve.
* [ReserveTransfer](Erdos917/ReserveTransfer.lean) transfers certificates that use the reserve to an asymptotic bound for both notions of criticality.
* [Selection](Erdos917/Selection.lean) chooses each full private family before imposing the visibility condition.
* [PairedSelection](Erdos917/PairedSelection.lean) charges the pair overlap once and uses the triple overlap for any second charge.
* [WeightedShared](Erdos917/WeightedShared.lean) weights the shared-color estimate by any real factor at least one, retaining unused reach on the third shore.
* [JointBound](Erdos917/JointBound.lean) applies the weighted estimate to the two visible selections.
* [JointProgram](Erdos917/JointProgram.lean) adds the weighted inequalities to the program with the entire common excess reserved.
* [Cases3910Setup](Erdos917/Cases3910Setup.lean) fixes the price lists for the bound of 0.3045.
* [Cases3910Total](Erdos917/Cases3910Total.lean) joins all 475 leaves of the certificate at target 3910.
* [Density3045](Erdos917/Density3045.lean) proves the bound of 0.3045 for six-critical graphs.
* [AvoidMatch](Erdos917/AvoidMatch.lean) chooses external targets disjoint from both endpoints of an internal cover matching.
* [CombinedBatch](Erdos917/CombinedBatch.lean) charges the two matchings together, including the cases of shores of order at most two.
* [DisjointBound](Erdos917/DisjointBound.lean) realizes the three strengthened private matching bounds on one triangle.
* [TriangleFloor](Erdos917/TriangleFloor.lean) defines a common reference cost for an arbitrary triangle and bounds all coordinates.
* [FloorBudget](Erdos917/FloorBudget.lean) bounds the three disjoint shores without a greedy order.
* [FloorSide](Erdos917/FloorSide.lean) proves the matching and private witness charges relative to a common reference cost.
* [UniformTriangle](Erdos917/UniformTriangle.lean) realizes the cost constraints whenever a retained triangle is too cheap.
* [FloorRows](Erdos917/FloorRows.lean) encodes the arbitrary-triangle test with integer coefficients.
* [UniformViews](Erdos917/UniformViews.lean) checks every row of this test against the graph inequalities.
* [FloorCertificate](Erdos917/FloorCertificate.lean) provides a single integer certificate for the arbitrary-triangle test.
* [TriangleGap](Erdos917/TriangleGap.lean) proves that the sum of the shifted costs of every retained triangle exceeds the global minimum by more than 0.711 times the shifted order, under the screened low-cost hypotheses.
* [PricedRectangle](Erdos917/PricedRectangle.lean) prices edges between two sets by endpoint excess, with arbitrary nonnegative weights.
* [SingleView](Erdos917/SingleView.lean) uses the common visible anchor to price every edge across a rectangle.
* [FanBound](Erdos917/FanBound.lean) pairs the first two shores with the opposite single-anchor classes.
* [FanProgram](Erdos917/FanProgram.lean) adds integer rows for both classes with the common-neighborhood cost reserved.
* [FanTransfer](Erdos917/FanTransfer.lean) transfers certificates for the enlarged program to the six-critical problem.
* [Cases3920Setup](Erdos917/Cases3920Setup.lean) fixes the price lists for the bound of 0.304.
* [Cases3920Total](Erdos917/Cases3920Total.lean) combines all 3,117 leaves at target 3920.
* [Density304](Erdos917/Density304.lean) proves the bound of 0.304 for six-critical graphs.
* [OddCycle](Erdos917/OddCycle.lean) proves edge criticality of odd cycles by cutting the cyclic order at a deleted edge.
* [JoinColors](Erdos917/JoinColors.lean) provides the obstruction and the coloring after deletion of a cross edge.
* [JoinCritical](Erdos917/JoinCritical.lean) counts the edges in a complete join and proves criticality for the two-cycle construction.
* [OreAttach](Erdos917/OreAttach.lean) handles all three kinds of edge deletion in an Ore composition with a six-clique.
* [ConstructionCount](Erdos917/ConstructionCount.lean) computes the net gain of fourteen edges and relabels arbitrary finite constructions.
* [SixMaximum](Erdos917/SixMaximum.lean) bounds the strict extremal function on even and odd orders.
* [Extremal](Erdos917/Extremal.lean) proves the interval for the lower and upper limits and identifies the remaining upper-bound problem.
* [RunningMaximum](Erdos917/RunningMaximum.lean) proves that allowing isolated vertices gives the running maximum, and proves equivalence of the two asymptotic questions.
* [ChainTarget](Erdos917/ChainTarget.lean) propagates target colors through binary lists, including targets with three missing labels.
* [ChainSource](Erdos917/ChainSource.lean) restores the forced vertices and proves that a single obstruction cannot pay for two targets at a center.
* [ChainTally](Erdos917/ChainTally.lean) counts the resulting distinct obstruction labels.
* [ChainBinary](Erdos917/ChainBinary.lean) deducts both kinds of private-neighbor labels from a binary list.
* [ChainSmall](Erdos917/ChainSmall.lean) compares the visible and hidden centers of a vertex with three missing labels.
* [ChainCost](Erdos917/ChainCost.lean) proves the bound with leading coefficient 12/7 and a correction for vertices missing all four anchors.
* [ChainTriangle](Erdos917/ChainTriangle.lean) charges both common neighbors and internal edges using the new four-clique inequality.
* [ChainProgram](Erdos917/ChainProgram.lean) adds the common excess, private matching and single-anchor charges from the chain inequality.
* [ChainTransfer](Erdos917/ChainTransfer.lean) uses the same common excess to transfer the new quadratic certificate to graphs.
* [Cases3930Setup](Erdos917/Cases3930Setup.lean) fixes the price lists for the bound of 0.3035.
* [Cases3930Total](Erdos917/Cases3930Total.lean) combines all 1,205 leaves at target 3930.
* [Density3035](Erdos917/Density3035.lean) proves the bound of 0.3035 for six-critical graphs.
* [Extremal3035](Erdos917/Extremal3035.lean) applies the bound of 0.3035 to the extremal function.
* [TwoTargets](Erdos917/TwoTargets.lean) separates the reached rows from the other rows of a witness set.
* [TwoRows](Erdos917/TwoRows.lean) combines both exterior estimates even for non-nested target sets.
* [TwoPrice](Erdos917/TwoPrice.lean) charges the width left once the private columns have been counted.
* [TwoProgram](Erdos917/TwoProgram.lean) encodes the remaining rectangle on all three shores.
* [TwoTransfer](Erdos917/TwoTransfer.lean) transfers certificates with the remaining width to the graph bound.
* [PairArcs](Erdos917/PairArcs.lean) partitions all arcs using a matching from a minimum cover into its complement.
* [PairSurplus](Erdos917/PairSurplus.lean) charges a pair of opposite retained edges after both matching payments.
* [PairSumBound](Erdos917/PairSumBound.lean) bounds the cost-weighted internal arc count by the surplus on matched and unmatched vertices.
* [PairTangent](Erdos917/PairTangent.lean) converts the weighted estimate into quadratic inequalities with two free parameters.
* [PairShore](Erdos917/PairShore.lean) compares the marked and chain four-clique bounds on one shore.
* [Cheapest](Erdos917/Cheapest.lean) chooses a minimum-sum retained triangle and proves the three replacement bounds.
* [ChosenData](Erdos917/ChosenData.lean) keeps the three local prices distinct from the global lower bound.
* [ChosenSide](Erdos917/ChosenSide.lean) bounds the charged arcs on each shore of the chosen triangle.
* [ChosenRows](Erdos917/ChosenRows.lean) encodes the minimum-triangle program with an adjustable gap and a list of slopes.
* [ChosenViews](Erdos917/ChosenViews.lean) interprets the rows of this program in a three-shore account.
* [ChosenProgram](Erdos917/ChosenProgram.lean) accounts for the remaining vertices at the common lower price.
* [ChosenTriangle](Erdos917/ChosenTriangle.lean) obtains this account from any minimum-sum triangle with the stated price bounds.
* [Cases758Setup](Erdos917/Cases758Setup.lean) fixes the gap at 758 thousandths.
* [Cases758Total](Erdos917/Cases758Total.lean) joins the 218 leaves of the minimum-triangle certificate.
* [Triangle758](Erdos917/Triangle758.lean) raises the uniform triangle gap from 0.711 to 0.758 under the same hypotheses. This is a local inequality, with the density theorem unchanged.
* [RestShore](Erdos917/RestShore.lean) subtracts the charge of a full matching before estimating costs on the remaining vertices.
* [PartPrice](Erdos917/PartPrice.lean) bounds missing pairs for an arbitrary part of a shore using the gap of 0.758.
* [SplitSide](Erdos917/SplitSide.lean) permits distinct slopes for the two ends of an edge, with or without the matched pairs.
* [SplitBudget](Erdos917/SplitBudget.lean) charges the two disjoint exterior classes against the same total budget.
* [MatchSide](Erdos917/MatchSide.lean) realizes the matching inequalities simultaneously on all three shores.
* [LocalIncidence](Erdos917/LocalIncidence.lean) charges only the retained incidences of matched vertices.
* [LocalTangent](Erdos917/LocalTangent.lean) uses a maximum-degree bound in the matching inequality.
* [LocalWeight](Erdos917/LocalWeight.lean) restricts the four-clique correction to actual missing incidences.
* [LocalHoles](Erdos917/LocalHoles.lean) accounts for missing pairs to the single-anchor class.
* [DegreeRemainder](Erdos917/DegreeRemainder.lean) eliminates the unknown internal degree by a square inequality.
* [IncidentPrice](Erdos917/IncidentPrice.lean) combines the local weights and the degree remainder on one shore.
* [IncidentSide](Erdos917/IncidentSide.lean) records the incidence inequalities on all three shores.
* [RefinedTriangle](Erdos917/RefinedTriangle.lean) realizes the strengthened bounds simultaneously in a screened graph.
* [MatchingProgram](Erdos917/MatchingProgram.lean) writes the matching and local incidence prices as integer quadratic forms.
* [SplitProgram](Erdos917/SplitProgram.lean) eliminates the two exterior bills separately and together.
* [RefinedProgram](Erdos917/RefinedProgram.lean) transfers certificates for the combined system to screened graphs.
* [Cases3940Setup](Erdos917/Cases3940Setup.lean) fixes the price lists for the bound of 0.303.
* [Cases3940Total](Erdos917/Cases3940Total.lean) combines 1,198 leaves at target 3940.
* [Density303](Erdos917/Density303.lean) proves the bound of 0.303 for edge-critical six-chromatic graphs.
* [Extremal303](Erdos917/Extremal303.lean) bounds both extremal densities between 1/4 and 0.303 in the limit.
* [PrivateLink](Erdos917/PrivateLink.lean) excludes both sets of witnesses from the selected common neighborhood and bounds its cost.
* [PrivateCap](Erdos917/PrivateCap.lean) combines the global cost with the price of all private edges in a batch.
* [ExteriorBase](Erdos917/ExteriorBase.lean) pays for the third anchor exception in the exterior cost estimate.
* [LinkAllowance](Erdos917/LinkAllowance.lean) eliminates the size of the chosen link and covers small shores.
* [LinkShore](Erdos917/LinkShore.lean) combines the common neighborhood estimate with the matching discount.
* [BatchGroup](Erdos917/BatchGroup.lean) counts common nonneighbors of disjoint private edges inside a larger set.
* [InternalPrice](Erdos917/InternalPrice.lean) uses the triangle cost gap to bound internal edges in a neighborhood.
* [GroupFlow](Erdos917/GroupFlow.lean) bounds the missing pairs that must fall within the union of three classes.
* [GroupRest](Erdos917/GroupRest.lean) bounds the internal arcs left after deleting matched vertices.
* [Placement](Erdos917/Placement.lean) charges missing pairs from the third shore to one shore and one single-anchor class.
* [PlaceSet](Erdos917/PlaceSet.lean) uses separate exterior costs for the two placement inequalities.
* [LinkSet](Erdos917/LinkSet.lean) instantiates the private-link estimate on the three cyclic shores.
* [LinkedTriangle](Erdos917/LinkedTriangle.lean) proves that the refined, private-link and placement estimates hold for one choice of covers.
* [LinkProgram](Erdos917/LinkProgram.lean) expresses the private-link inequality for a list of slopes in the range from 0 to 64.
* [PlaceProgram](Erdos917/PlaceProgram.lean) encodes the two placement inequalities using the existing coordinates.
* [LinkedProgram](Erdos917/LinkedProgram.lean) shows the enlarged system is valid on a single triangle.
* [LinkedTransfer](Erdos917/LinkedTransfer.lean) transfers any verified bound on this system to the two critical graph formulations for sufficiently large orders.
* [ShiftProduct](Erdos917/ShiftProduct.lean) restricts the crossing estimate to subsets of two shores and bounds the resulting cover size.
* [ShiftScalar](Erdos917/ShiftScalar.lean) turns a product of rank bounds into a quadratic inequality with nonnegative slopes.
* [CappedFlow](Erdos917/CappedFlow.lean) caps the count of internal neighbors at the number of missing pairs that a row needs to pay.
* [TruncatedSum](Erdos917/TruncatedSum.lean) sums the capped counts and bounds their cost before eliminating the count.
* [ClassFlow](Erdos917/ClassFlow.lean) deducts both known cross counts and charges the remaining demand to the single-anchor class.
* [FlowSet](Erdos917/FlowSet.lean) uses the two capped estimates with the same exterior costs as the earlier placement bounds.
* [FlowProgram](Erdos917/FlowProgram.lean) encodes the capped count in the same quadratic coordinates and proves both lists of rows correct.
* [FlowTransfer](Erdos917/FlowTransfer.lean) transfers a certificate for the capped list to a bound on sufficiently large screened graphs.
* [ShiftRow](Erdos917/ShiftRow.lean) chooses a cover and a rank estimate at a new third anchor.
* [RankAggregate](Erdos917/RankAggregate.lean) sums the rank bounds at all choices of that anchor.
* [ShiftCost](Erdos917/ShiftCost.lean) bounds the combined cost of these covers.
* [ShiftCollect](Erdos917/ShiftCollect.lean) records a uniform family of inequalities as the third anchor varies.
* [ShiftBudget](Erdos917/ShiftBudget.lean) bounds the missing pairs meeting both sides of an enlarged shore.
* [ShiftSystem](Erdos917/ShiftSystem.lean) combines those budgets with the rank inequalities for changing the third anchor.
* [ShiftBound](Erdos917/ShiftBound.lean) eliminates the intermediate counts by a scalar inequality.
* [ShiftSet](Erdos917/ShiftSet.lean) uses both orders of the first two anchors with one choice of covers.
* [Cases3945Setup](Erdos917/Cases3945Setup.lean) fixes the price lists for the bound of 0.30275.
* [Cases3945Total](Erdos917/Cases3945Total.lean) combines 6,141 leaves at target 3945.
* [Density30275](Erdos917/Density30275.lean) proves the bound of 0.30275 for edge-critical six-chromatic graphs.
* [Extremal30275](Erdos917/Extremal30275.lean) bounds both extremal densities between 1/4 and 0.30275 in the limit.
* [Concentrate](Erdos917/Concentrate.lean) shows how the penalized weighted arc count changes when mass moves across a nonedge.
* [CliqueReduction](Erdos917/CliqueReduction.lean) reduces the weighted maximum to complete supports.
* [CliquePrices](Erdos917/CliquePrices.lean) bounds the score of a pair or triple using edge and triangle charges.
* [CliqueBound](Erdos917/CliqueBound.lean) proves the quadratic estimate under the three local pricing hypotheses.
* [WeightedArcs](Erdos917/WeightedArcs.lean) applies the weighted estimate to ordinary arcs in a retained neighborhood.
* [PricedInternal](Erdos917/PricedInternal.lean) uses the uniform triangle gap and the four-clique estimate to bound internal arcs.
* [CliquePlacement](Erdos917/CliquePlacement.lean) prices the residual union of two classes using clique concentration.
* [CliqueSet](Erdos917/CliqueSet.lean) proves the two opposite orientations of the clique estimate.
* [AfterFlow](Erdos917/AfterFlow.lean) prices truncated neighbor counts after removing matched vertices.
* [AfterSet](Erdos917/AfterSet.lean) obtains both truncated estimates for the same triangle and matching data.
* [CancelSide](Erdos917/CancelSide.lean) cancels the internal arc variable at the exact multiplier 7/2.
* [CancelProgram](Erdos917/CancelProgram.lean) records the resulting quadratic inequalities in the original shore coordinates.
* [MatchedTriangle](Erdos917/MatchedTriangle.lean) retains all three cover witnesses at a minimum-cost triangle.
* [FloorPool](Erdos917/FloorPool.lean) reserves the full excess outside the three shores and common neighborhood.
* [FloorBatch](Erdos917/FloorBatch.lean) charges one exterior private matching and an internal cover matching simultaneously.
* [FloorJoint](Erdos917/FloorJoint.lean) realizes the three charges using the same graph data.
* [FloorRates](Erdos917/FloorRates.lean) gives three simultaneous upper bounds on the exterior reserve.
* [ChosenPayments](Erdos917/ChosenPayments.lean) transfers the exterior charges to nine additional integer rows.
* [Cases769Setup](Erdos917/Cases769Setup.lean) sets the parameters for the minimum-triangle bound of 0.769.
* [Cases769Total](Erdos917/Cases769Total.lean) combines all 679 certificate leaves for the minimum-triangle bound.
* [Triangle769](Erdos917/Triangle769.lean) proves the uniform cost gap of 0.769 for every retained triangle under the low-cost hypothesis.
* [TriangleRate](Erdos917/TriangleRate.lean) uses a triangle cost bound in thousandths to price adjacent pairs.
* [RateSplit](Erdos917/RateSplit.lean) applies the variable price to rectangles on either side of a shore.
* [RatePlacement](Erdos917/RatePlacement.lean) charges internal arcs after a matching at the given price.
* [RatePlaceSet](Erdos917/RatePlaceSet.lean) checks both placements using the same exterior costs.
* [RateFlow](Erdos917/RateFlow.lean) uses the price in the truncated missing-pair count.
* [RateFlowSet](Erdos917/RateFlowSet.lean) gives both truncated counts for one anchor triple.
* [RateLinked](Erdos917/RateLinked.lean) selects graph data that simultaneously realize the priced inequalities.
* [RateOutside](Erdos917/RateOutside.lean) eliminates exterior costs from the variable-price rows.
* [RateRefined](Erdos917/RateRefined.lean) combines the incidence and rectangle rows for the chosen rate.
* [RatePlaces](Erdos917/RatePlaces.lean) encodes placements with an adjustable triangle bound.
* [RateSystem](Erdos917/RateSystem.lean) combines the priced inequalities with the private-link estimates.
* [RateCapped](Erdos917/RateCapped.lean) encodes both truncated counts for every pair of slopes.
* [RateTransfer](Erdos917/RateTransfer.lean) transfers a certificate at any verified triangle rate to the edge estimate.
* [CertifiedRate](Erdos917/CertifiedRate.lean) supplies the verified triangle rate of 769 thousandths to the density program.
* [ChargedNeighbors](Erdos917/ChargedNeighbors.lean) allocates costs at one or two centers of a set with degree requirements.
* [TwoCenters](Erdos917/TwoCenters.lean) bounds the cost of these degree requirements when every triangle pays at least three edge prices.
* [DemandClique](Erdos917/DemandClique.lean) uses replacement in a maximum-weight clique to price overlapping neighborhoods.
* [DemandSum](Erdos917/DemandSum.lean) deduces a degree estimate from a price bound on every clique.
* [DemandTriple](Erdos917/DemandTriple.lean) handles sets without four-cliques using only two edge prices per triangle.
* [PriceDemand](Erdos917/PriceDemand.lean) charges repeated missing pairs inside a retained neighborhood using a verified triangle rate.
* [DemandRows](Erdos917/DemandRows.lean) counts outside witnesses that miss many targets on the third shore.
* [DemandBatch](Erdos917/DemandBatch.lean) translates simultaneous row deficits into degree demands within a union of two classes.
* [DemandShore](Erdos917/DemandShore.lean) gives a family of cost inequalities for the witnesses on a shore.
* [Representative](Erdos917/Representative.lean) rules out a four-cycle through a certified bridge by fixing one row.
* [RepresentativeBound](Erdos917/RepresentativeBound.lean) bounds the eligible blocker counts for a chosen representative.
* [RepresentativeSum](Erdos917/RepresentativeSum.lean) averages the bridge inequalities over the independent representatives.
* [RepresentativePrice](Erdos917/RepresentativePrice.lean) charges the resulting deficits to the exterior counts of the shore.
* [RepresentativeTangent](Erdos917/RepresentativeTangent.lean) deduces quadratic inequalities with two free nonnegative parameters.
* [Cases3949Setup](Erdos917/Cases3949Setup.lean) fixes the price lists at triangle rate 769 for the bound of 0.30255.
* [Cases3949Total](Erdos917/Cases3949Total.lean) combines 6,906 leaves at target 3949.
* [Density30255](Erdos917/Density30255.lean) proves the bound of 0.30255 for edge-critical six-chromatic graphs.
* [Extremal30255](Erdos917/Extremal30255.lean) bounds both extremal densities between 1/4 and 0.30255 in the limit.
* [DemandLeak](Erdos917/DemandLeak.lean) bounds the cost of vertex demands with a shared allowance and a separate allowance per vertex.
* [DemandShift](Erdos917/DemandShift.lean) moves the excess of selected targets onto their matched witnesses.
* [PairedRows](Erdos917/PairedRows.lean) bounds the two neighborhood counts along each private edge.
* [PairBudget](Erdos917/PairBudget.lean) adds the row inequalities and charges the common neighbors of a pair.
* [PairPriceLeak](Erdos917/PairPriceLeak.lean) divides the common-neighbor reserve between the two allowances.
* [PeakPair](Erdos917/PeakPair.lean) prices common neighbors that can occur for several witnesses at once.
* [RowCluster](Erdos917/RowCluster.lean) proves the simultaneous degree inequality for a batch of pairs.
* [PairSelection](Erdos917/PairSelection.lean) selects stable targets away from a fixed internal matching.
* [PairStar](Erdos917/PairStar.lean) gives the cost inequality for paired witnesses on a shore.
* [PairEnvelope](Erdos917/PairEnvelope.lean) combines the two price ceilings into one quadratic inequality.
* [ViewFloor](Erdos917/ViewFloor.lean) prices a class using its cheapest member and the costs of its neighbors.
* [ViewNeighborhood](Erdos917/ViewNeighborhood.lean) uses the replacement inequalities on two shores after removing matched endpoints.
* [CenterLimit](Erdos917/CenterLimit.lean) permits an adjustable reduction of the global floor in a common-neighbor bound.
* [CenterBudget](Erdos917/CenterBudget.lean) reserves the excess on all three single-anchor classes simultaneously.
* [CenterPrices](Erdos917/CenterPrices.lean) bounds the costs of the three shores at the reduced floor.
* [CenterMatched](Erdos917/CenterMatched.lean) retains the exact total cost and the matching data of a minimum-sum triangle.
* [CenterRates](Erdos917/CenterRates.lean) bounds the exterior reserve in three ways.
* [CenterView](Erdos917/CenterView.lean) applies each single-anchor estimate to the same shore coordinates.
* [CenterData](Erdos917/CenterData.lean) realizes all three single-anchor charges for one minimum-sum triangle.
* [CenterRows](Erdos917/CenterRows.lean) writes each choice of slopes as a quadratic form.
* [CenterProgram](Erdos917/CenterProgram.lean) combines the three classes and the common-neighbor charges.
* [RateCriterion](Erdos917/RateCriterion.lean) deduces a triangle rate from a certificate at adjustable total cost.
* [CentralBudget](Erdos917/CentralBudget.lean) keeps the exact excess on common neighbors and relaxes the common-neighbor bound.
* [CentralLinked](Erdos917/CentralLinked.lean) realizes the greedy data without the earlier batch bounds.
* [CentralBounds](Erdos917/CentralBounds.lean) bounds a single exterior amount by several common-neighbor estimates.
* [CentralBase](Erdos917/CentralBase.lean) combines the residual and joint estimates.
* [CentralPlaces](Erdos917/CentralPlaces.lean) uses the same exterior amount for private links and capped flows.
* [CentralMatching](Erdos917/CentralMatching.lean) includes matching and incidence inequalities at the relaxed ceiling.
* [CentralSystem](Erdos917/CentralSystem.lean) combines the relaxed greedy inequalities.
* [StarCeiling](Erdos917/StarCeiling.lean) bounds the sum of the greedy costs to justify the witness price.
* [WitnessSide](Erdos917/WitnessSide.lean) compares paired witnesses with witnesses of the third shore.
* [WitnessSet](Erdos917/WitnessSet.lean) realizes both comparisons in both orders.
* [WitnessForm](Erdos917/WitnessForm.lean) clears the denominators in the witness charge.
* [WitnessForms](Erdos917/WitnessForms.lean) encodes both witness inequalities for one order of anchors.
* [RepresentativePair](Erdos917/RepresentativePair.lean) uses each of the other two shores for a representative estimate.
* [RepresentativeSet](Erdos917/RepresentativeSet.lean) collects the six directed representative bounds.
* [RepresentativeForm](Erdos917/RepresentativeForm.lean) turns an averaged bridge estimate into integral quadratic forms.
* [WitnessSystem](Erdos917/WitnessSystem.lean) combines the directed representative and private-witness rows.
* [WitnessTransfer](Erdos917/WitnessTransfer.lean) reduces the greedy bound to a triangle rate and a certificate for the combined system.
* [RootedRelation](Erdos917/RootedRelation.lean) counts ordered pairs of a reflexive symmetric relation.
* [RootedSquare](Erdos917/RootedSquare.lean) bounds the square of the order using an upper bound on the size of a separated set.
* [RootedPins](Erdos917/RootedPins.lean) uses a five-coloring after edge deletion to single out common neighbors.
* [RootedPrivate](Erdos917/RootedPrivate.lean) obtains two local bounds on private sets, also implied by an induced matching bound.
* [RootedHits](Erdos917/RootedHits.lean) counts how many neighbors of the root can be singled out by fixed vertices.
* [RootedCross](Erdos917/RootedCross.lean) uses different private set bounds for the two sides of a sum over a neighborhood.
* [RootedCubic](Erdos917/RootedCubic.lean) bounds the third moment of common-neighbor counts.
* [RootedCut](Erdos917/RootedCut.lean) controls a cut using the sum of degrees on its complementary side.
* [RootedStability](Erdos917/RootedStability.lean) bounds the edge count and the edit distance to a complete bipartite graph at the same cut.
* [RootedQuarter](Erdos917/RootedQuarter.lean) derives a local quarter bound with a degree allowance and a stability estimate.
* [RootedMatching](Erdos917/RootedMatching.lean) specializes the finite estimate to induced matchings.
* [RootedLimit](Erdos917/RootedLimit.lean) proves the asymptotic quarter upper bound if the induced matching number is $o(\sqrt n)$.
* [RootedExceptions](Erdos917/RootedExceptions.lean) forces many large private sets at every vertex of near-maximum degree in a graph exceeding the quarter bound by a fixed proportion.
* [RootedWidth](Erdos917/RootedWidth.lean) defines the maximum size of a private set and proves attainment.
* [RootedCharge](Erdos917/RootedCharge.lean) normalizes each common degree using its own private set size.
* [RootedRow](Erdos917/RootedRow.lean) bounds a sum with inverse products of local private set sizes.
* [RootedLow](Erdos917/RootedLow.lean) controls the sum of squared common degrees in each row with a small product.
* [RootedProducts](Erdos917/RootedProducts.lean) bounds the number of small products in a neighborhood by a cubic inequality.
* [RootedTriangles](Erdos917/RootedTriangles.lean) counts ordered triangles with each choice of root.
* [RootedLower](Erdos917/RootedLower.lean) derives the triangle lower bound from the average degree.
* [RootedScores](Erdos917/RootedScores.lean) tests all three products in a triangle.
* [RootedAbundant](Erdos917/RootedAbundant.lean) forces at least $2\varepsilon n |E(F)|$ ordered triangles passing all three tests at threshold $\varepsilon^3 n$ whenever $|E(F)|\ge (1/4+\varepsilon)n^2$.
* [RootedWitness](Erdos917/RootedWitness.lean) extracts three private sets, one in each common neighborhood, with explicit lower bounds on all three products.
* [RootedPalette](Erdos917/RootedPalette.lean) bounds the number of ordered color pairs by twelve after deleting one edge.
* [RootedCell](Erdos917/RootedCell.lean) extracts a matching from a single color pair.
* [RootedAnchored](Erdos917/RootedAnchored.lean) places one side of an induced matching inside the given common neighborhood.
* [RootedTriple](Erdos917/RootedTriple.lean) converts all three product inequalities into statements about induced matchings.
* [RootedPairBound](Erdos917/RootedPairBound.lean) gives the quarter bound when the second largest of the three induced matching sizes is uniformly $o(\sqrt n)$ over all triangles. A matching only has to place one side in the designated link.
* [RootedTrim](Erdos917/RootedTrim.lean) minimizes the size of the largest private set after removing possible endpoints.
* [RootedMutual](Erdos917/RootedMutual.lean) counts deletions made separately in the two directions of a neighborhood.
* [RootedLight](Erdos917/RootedLight.lean) bounds the number of surviving pairs with small product.
* [RootedRobust](Erdos917/RootedRobust.lean) allows the exceptional points to vary from one link to the next.
* [RootedResistance](Erdos917/RootedResistance.lean) finds at least $2\varepsilon n |E(F)|$ ordered triangles meeting the three product tests even under independent link deletions.
* [RootedPersistent](Erdos917/RootedPersistent.lean) forces two links to support large induced matchings after every allowed exclusion on the designated side.
* [RootedTrimBound](Erdos917/RootedTrimBound.lean) gives the finite quarter bound with at most $\varepsilon n/4$ exceptional points per link.
* [RootedTrimLimit](Erdos917/RootedTrimLimit.lean) establishes the corresponding asymptotic estimate with a sublinear allowance on each link.
* [OutsidePrivate](Erdos917/OutsidePrivate.lean) separates private sets according to whether their witnesses avoid a specified set of vertices.
* [OutsideProfile](Erdos917/OutsideProfile.lean) allows different matching bounds before and after deleting vertices.
* [OutsidePins](Erdos917/OutsidePins.lean) applies the private set argument to the unrestricted side of each bridge.
* [OutsideCount](Erdos917/OutsideCount.lean) bounds a second moment by the product of two private set bounds.
* [OutsideMean](Erdos917/OutsideMean.lean) turns the second moment into a count of target edges.
* [OutsideRank](Erdos917/OutsideRank.lean) uses a dimension count when both witnesses belong to the exceptional set.
* [OutsideRectangle](Erdos917/OutsideRectangle.lean) combines the three types of bridge certificates.
* [OutsideEdges](Erdos917/OutsideEdges.lean) counts crossing edges before and after deleting the anchor vertices.
* [OutsideAnchor](Erdos917/OutsideAnchor.lean) applies the rectangle estimate to a triangle and a pair of disjoint sets.
* [OutsidePaths](Erdos917/OutsidePaths.lean) counts rooted walks of length four between two vertex sets.
* [OutsideMoment](Erdos917/OutsideMoment.lean) shows that a dense cut supplies an anchor pair with many closed walks.
* [OutsideColor](Erdos917/OutsideColor.lean) bounds internal arcs using cuts from the six color classes.
* [OutsideCuts](Erdos917/OutsideCuts.lean) applies the matching product bound to a single neighborhood.
* [OutsideCut](Erdos917/OutsideCut.lean) proves a finite density and stability estimate allowing an exceptional set of vertices.
* [OutsideLimit](Erdos917/OutsideLimit.lean) establishes the asymptotic quarter bound if $|B|=o(n)$ and $\mu(G-B)(1+\mu(G))=o(n)$, with $\mu$ denoting the induced matching number.
* [OutsideForcing](Erdos917/OutsideForcing.lean) forces induced matchings with both endpoints outside any prescribed exceptional set of permitted size.
* [OutsidePacking](Erdos917/OutsidePacking.lean) packs vertex-disjoint induced matchings covering a positive fraction of the vertices above density one quarter.
* [LinkWindow](Erdos917/LinkWindow.lean) estimates the contributions of two separate exceptional witness sets.
* [LinkRetain](Erdos917/LinkRetain.lean) bounds the number of edges lost when a link is restricted.
* [LinkCorner](Erdos917/LinkCorner.lean) uses two local matching profiles at the opposite corners of a rooted four-cycle.
* [LinkThin](Erdos917/LinkThin.lean) bounds the internal arcs that pass the local product test.
* [LinkTotal](Erdos917/LinkTotal.lean) sums the costs of the three choices of root.
* [LinkAbundance](Erdos917/LinkAbundance.lean) forces at least $\varepsilon n^3$ ordered triangles resisting the local test when the density is at least $1/4+\varepsilon$ and the graph is sufficiently large.
* [LinkSelection](Erdos917/LinkSelection.lean) relates local private sets to matchings with both endpoints avoiding a given set.
* [LinkCaps](Erdos917/LinkCaps.lean) pairs a matching bound on each link with the stronger deletion bound on the other link.
* [LinkRobust](Erdos917/LinkRobust.lean) forces two links on the same triangle to contain endpoints of matchings outside any specified set within budget.
* [LinkSchedule](Erdos917/LinkSchedule.lean) packs matchings from a prescribed list of vertex sets with disjoint supports.
* [LinkForcing](Erdos917/LinkForcing.lean) selects two incident edges of a triangle before the order of the requested matchings is specified.
* [LinkPairPrice](Erdos917/LinkPairPrice.lean) permits exceptions among the ordered triangles.
* [LinkLimit](Erdos917/LinkLimit.lean) proves the asymptotic upper bound of $1/4$ when almost every triangle has small local products.

</details>

## Block representations of neighbor incidences

[FitRows](Erdos917/FitRows.lean) allows a block of $k$ copies of each vertex and $r$ common generators. Every represented incidence must give the identity on the selected vertex and zero on non-neighbors. [FitCount](Erdos917/FitCount.lean) prices this family at $r/k$ per side. [FitSplit](Erdos917/FitSplit.lean) charges a private-selection bound only on incidences outside the represented family.

[FitAbundance](Erdos917/FitAbundance.lean) forces many triangles that fail this combined test at every root if the density exceeds one quarter by a fixed amount. [FitLimit](Erdos917/FitLimit.lean) proves the quarter bound under a local condition on almost all triangles. In particular, it suffices that all neighbor incidences admit block representations with $r/k=o(n)$. These are conditional results.

## Reverse Hamming balls as bridge witnesses

[CubeCenters](Erdos917/CubeCenters.lean) treats selected incidences where a witness contains the whole label class of its center and every label agreeing with the center in at most $L$ positions out of $d$, with $L<d$. For each of the two sides, [CubeKernel](Erdos917/CubeKernel.lean) removes the middle levels of the sign expansion and [CubeBand](Erdos917/CubeBand.lean) bounds the remaining dimension by $d 2^d/L^2$ for $L>0$. The number of pairs admitting these bridge certificates is at most $2d 2^d |V|/L^2$. This estimate is for the specified incidences. The witnesses may contain arbitrary additional vertices.

## All incidences inside reverse balls

[CubeUnion](Erdos917/CubeUnion.lean) allows any incidence covered by a complete region consisting of a label and the ball of radius $R$ around its negative. A witness can be a union of such regions. The bound for bridge pairs remains $2d 2^d |V|/L^2$ when $0<L<d$ and $2L\le R$. [CubeSharp](Erdos917/CubeSharp.lean) gives a kernel with a strictly positive coefficient on the whole outer sphere. [CubeMetric](Erdos917/CubeMetric.lean) moves that sphere to detect the designated point without leaving the allowed ball.

## A common neighbor of a matched pair

[PairedShore](Erdos917/PairedShore.lean) uses a second marked four-clique if an exterior vertex sees both endpoints of a matching edge. After paying for the matching this reserves only one position per pair. [SavedRectangle](Erdos917/SavedRectangle.lean) keeps a rectangle of width $y-m$, where $y$ is the size of the shore and $m$ the size of its minimum vertex cover. [SavedSet](Erdos917/SavedSet.lean) bounds the flow to a third shore in both orders. These lemmas are independent of the integer certificates for the current density bound.

## Matching savings for a cheapest triangle

[ViewPair](Erdos917/ViewPair.lean) gives a strengthened reserve inequality for the vertices that see just one anchor of a cheapest triangle. Every matching edge in the other two shores consumes one position. The [marked clique estimate](Erdos917/ViewMarked.lean) pays for the second incidence when it occurs. This is available separately from the certificate used for the current triangle bound.

## A triangle cost gap of 0.776

[Triangle776](Erdos917/Triangle776.lean) proves that if the normalized cost is less than 0.3958, the screened graph satisfies the triangle rate 0.776. The auxiliary contribution 0.002 is included in the [certificate at 0.778](Erdos917/Cases778Total.lean). [WitnessTransfer](Erdos917/WitnessTransfer.lean) uses this estimate in the proof of the bound of 0.3021.

## Different samples for different witnesses

[FitDecode](Erdos917/FitDecode.lean) and [FitRepeat](Erdos917/FitRepeat.lean) give a Vandermonde construction. If every requested incidence can use any $k$ distinct occurrences of its vertex, a common linear map recovers $k$ independent copies. The choice of the occurrences is allowed to depend on the incidence. [FitLocalCount](Erdos917/FitLocalCount.lean) uses the sizes of the two test sets for the bridge count.

[CubeSampleCount](Erdos917/CubeSampleCount.lean) applies the construction to a family of maps from the sign cube. For $m$ blocks on each side and test sets $X,Y$, the number $T$ of certified pairs satisfies $T k L^2 \le (|X|+|Y|)m d 2^d$. [CubeSamples](Erdos917/CubeSamples.lean) states the neighborhood and multiplicity hypotheses. These hypotheses have yet to be established for general critical graphs.

## Samples on a sphere

[CubeSphere](Erdos917/CubeSphere.lean) gives a finite criterion for neighborhoods containing all points within a prescribed distance of the antipode. The sample directions are normalized signed sums of vectors in a real normed space. [CubeSigned](Erdos917/CubeSigned.lean) controls the distance by short signed subsums. [CubeSphereCount](Erdos917/CubeSphereCount.lean) turns a sufficiently uniform cover on each side into a density bound for the certified edges. The existence of the finite covers is a hypothesis in these statements.

## Two stages of sampling and an induced matching obstruction

Write $M$ for an upper bound on the number of edges of an induced
matching. [Draw.double_log](Erdos917/DrawLimit.lean) proves the
asymptotic quarter upper bound for edge-critical six-chromatic graphs
under the hypothesis $M^2=o(n\log\log n)$. This includes
$M=O(\sqrt n)$. The hypothesis concerns the original graph. It is
not known here for general six-critical graphs.

[Draw.obstruction](Erdos917/DrawThreshold.lean) is a finite density
test with two distinct bounds. On one side it counts successful private
selections outside an arbitrary system of represented incidences.
On the opposite side it counts private selections with unrestricted
witnesses. The first sample is a tuple of columns with replacement.
Inside its common neighborhood a second independent vertex sample
tests all the conflict sets available to each vertex. The
[variance estimate](Erdos917/DrawVariance.lean) charges intersections
of sets at distinct coordinates. The
[moment calculation](Erdos917/DrawAggregate.lean) sums both costs
over every tuple. [Draw.log_window](Erdos917/DrawLog.lean) uses
$\lceil 4\sqrt{\log n}\rceil$ columns.

[Draw.surviving_many](Erdos917/DrawAbundance.lean) applies this test
to all three pairs of links of a triangle, allowing the rank bounds,
the retained vertices and the tests to vary from pair to pair.
[Draw.upper](Erdos917/DrawMatch.lean) allows separate bounds on
induced matchings before and after an exceptional vertex set is
removed.

## Two rank estimates for an edge in a neighborhood

These estimates are independent of the numerical certificate for $0.3021$. Work with a screened graph $F$ in a six-critical graph $G$. Fix a vertex $b$, a set $B$ of nonneighbors other than $b$ with shore data $(j,i,k)$, and an edge $xy$ inside $R=N_F(b)$. Write $z$ for the sum of the two missing degrees of $x,y$ into $B$, $U$ for the common neighbors of $b,x,y$, and $M$ for the number of missing pairs from $R$ to $B$.

Set

$$
L=4(n+2)-4c_b-3(c_x+c_y)-4|U|+2z,\qquad P=\max(0,2|B|-c_b-j-2z).
$$

[FanRank](Erdos917/FanRank.lean) proves $LP\le2M$ and $(L-m_1-m_2)P\le M$. Here $m_1,m_2$ are the minimum vertex cover sizes in $G$ on the two exclusive parts of $R\setminus\{x,y\}$, each containing the vertices adjacent in $F$ to just one specified endpoint. Both estimates use the same columns in $B$ and disjoint sets of rows.

[FanThreshold](Erdos917/FanThreshold.lean) gives conditions under which either $c_x+c_y>T$ or $z>t$. [FanMarked](Erdos917/FanMarked.lean) accounts for the missing degrees on matched edges. [FanFlow](Erdos917/FanFlow.lean) uses the increased prices to estimate missing pairs while retaining the original excess cost in the row bound.

## Independent sets in graphs with an endpoint class assigned to each edge

For a finite graph $J$, partition the vertices into $t\ge 1$ classes. Assign each edge to the class of one of its endpoints. Call this class the charge of the edge. The partition and charges need not give a proper coloring. Count ordered adjacent pairs with weight $1$ within each class and $1/t$ between classes, and write $P$ for their total weight. Let $R$ count ordered triangles with at least two different charges. Triangles with only one charge are unrestricted.

Take the [standard parameters](Erdos917/ChargeRates.lean) $B=1000t$ and $K=\exp(2\cdot 10^{12}t^4)$. For any $a>0$ with $Kae^B\le 1$, [Charge.independent](Erdos917/ChargeIndependent.lean) gives an independent set $U$ satisfying

$$
\frac78 a|V(J)|\le 100|U|+a^2P+\frac t8 K(ae^B)^3R.
$$

In particular, if $a^2P\le a|V(J)|/8$ and $tK(ae^B)^3R\le a|V(J)|$, then [Charge.independent_large](Erdos917/ChargeIndependent.lean) gives $|U|\ge a|V(J)|/160$.

The proof [maximizes a score](Erdos917/ChargeOpt.lean) over independent sets and vertex weights. It chooses one class for a [random extension](Erdos917/ChargeTest.lean) and adjusts the weights of vertices that remain available. A second calculation uses [correlated random weights](Erdos917/ChargePick.lean) to bound the [cost within the class](Erdos917/ChargeWithin.lean) and the [cost of common neighbors](Erdos917/ChargeAcross.lean). Only the mixed triangles enter the error term. This estimate on an auxiliary graph does not by itself change the unconditional density bound.

## A fourth root of a logarithm in the induced matching bound

Let $\mu(G)$ be the number of edges in a largest induced matching. For any eventually edge-critical six-chromatic graph sequence $G_n$ on $n$ vertices, [Selector.fourth_root](Erdos917/SelectorLimit.lean) proves

$$
\mu(G_n)^8=o(n^4\log n)\quad\Longrightarrow\quad
\limsup_{n\to\infty}\frac{|E(G_n)|}{n^2}\le\frac14.
$$

The theorem states the eventual strict inequality with $1/4+\varepsilon$ for each $\varepsilon>0$. It allows isolated vertices. The hypothesis is equivalent to $\mu(G_n)^2=o(n(\log n)^{1/4})$. This extends the range of the earlier [double logarithm estimate](Erdos917/DrawLimit.lean). The unconditional coefficient remains $0.3021$.

[Selector.with_exceptions](Erdos917/SelectorDelete.lean) allows a different matching bound after removing $o(n)$ vertices. Write $r_n$ for the bound after deletion and take $K_n\ge\max(\sqrt n,30\mu(G_n))$. The hypotheses are $K_n=o(n)$ and $(r_n K_n)^4=o(n^4\log(n/K_n))$. Vertices in the deleted set are isolated in the formal graph used for the smaller matching bound. They remain available in the original graph for the other bound.

### The finite selection inequality

Consider a table with $n$ rows and $n$ columns and at least $2n^2/L$ eligible cells, $L\ge1$. Each pair of distinct rows has at most $k$ conflict columns, where $k\ge\sqrt n$. In a set of rows, each row wants a column eligible for every row in the set and free of conflicts between that row and all the others. If every such simultaneous selection has size at most $m$, [Selector.necessary](Erdos917/SelectorLog.lean) gives

$$
\log(n/k)<(3\cdot10^{12}+5L)\left(1+\frac{40960L^2mk}{n}\right)^4.
$$

The [sample](Erdos917/SelectorSample.lean) consists of $t$ columns drawn with replacement. Make one copy of every common row at every position. Two distinct copies are adjacent when their rows coincide or conflict at either position. Charge the edge to a witnessing position. [Selector.cost_bound](Erdos917/SelectorCost.lean) controls the weighted edge count. Every triangle with multiple charges has an edge whose charge occurs once. [Selector.refresh](Erdos917/SelectorExchange.lean) averages over that coordinate, and [Selector.mixed_bound](Erdos917/SelectorMixed.lean) counts the exceptional triangles, including those with repeated rows. The independent set estimate above now gives [distinct rows with simultaneous choices](Erdos917/SelectorProject.lean). [Selector.selection](Erdos917/SelectorObstruction.lean) and the logarithm calculation finish the table estimate.

In the graph application the two sides of a [bridge rectangle](Erdos917/CrossingCorner.lean) play the roles of the rows and columns. A conflict column is selected by a witness as the sole common neighbor of two rows on the column side. The [private choices](Erdos917/DrawResidual.lean) and the [matching bounds](Erdos917/DrawMatch.lean) control the two parameters separately. [Selector.rectangle](Erdos917/SelectorRectangle.lean) combines the estimates with the rank bound for incidences involving the exceptional set. The [finite graph theorem](Erdos917/SelectorThreshold.lean) gives the explicit threshold in terms of the requested density surplus.

## A cube root of a logarithm in the matching condition

[Bias.cube_root](Erdos917/BiasLimit.lean) proves the eventual bound $|E(G_n)|<(1/4+\varepsilon)n^2$ for every $\varepsilon>0$ when $\mu(G_n)^6=o(n^3\log n)$, with $\mu$ the induced matching number. This applies, for example, to $\mu(G_n)=O(\sqrt n(\log n)^\gamma)$ for any fixed $\gamma<1/6$. It does not change the upper coefficient for arbitrary six-critical graphs.

[Bias.with_exceptions](Erdos917/BiasDelete.lean) allows $o(n)$ exceptional vertices. Take $r_n$ to bound the induced matching number after deletion and $K_n\ge\max(\sqrt n,30\mu(G_n))$. The conditions are $K_n=o(n)$ and $(r_nK_n)^3=o(n^3\log(n/K_n))$. The [finite graph statement](Erdos917/BiasUpper.lean) distinguishes the two roles.

With the table notation above, [Bias.necessary](Erdos917/BiasLog.lean) gives

$$
\log(n/k)<(15000+5L)\left(1+\frac{40960L^2mk}{n}\right)^3 .
$$

The key change is [Bias.independent](Erdos917/BiasIndependent.lean). It retains the additive estimate on independent sets with the smaller factor $K=\exp(11000t^3)$ when $B=1000t$. Starting with independent marks of probabilities $e^{-4B}w_z$, [BiasLikelihood](Erdos917/BiasLikelihood.lean) changes the probabilities on a specified set to $t w_z$. A [first moment estimate](Erdos917/BiasCount.lean) controls truncation. For two sets, separate the cases with and without a [mark in their intersection](Erdos917/BiasPair.lean). This bounds their joint contribution without the second moment of either full likelihood ratio. [BiasMiss](Erdos917/BiasMiss.lean) handles the triangles with a single charge by excluding vertices with a marked neighbor in their own class.

## A fourth power test for the induced matching number

For edge-critical six-chromatic graphs, [Variation.fourth_power](Erdos917/VariationLimit.lean) gives the eventual bound $|E(G_n)|<(1/4+\varepsilon)n^2$ for each $\varepsilon>0$ assuming

$$
 \mu(G_n)^4\log\log n=o(n^2\log n).
$$

Here $\mu(G_n)$ is the number of edges in a largest induced matching. For example, the condition holds if $\mu(G_n)=O(\sqrt n(\log n)^\gamma)$ for any fixed $\gamma<1/4$. [Variation.finite](Erdos917/VariationThreshold.lean) gives an explicit threshold. [Variation.with_exceptions](Erdos917/VariationDelete.lean) allows deletion of $o(n)$ vertices before bounding the matching number by $r_n$. Take $K_n\ge\max(\sqrt n,30\mu(G_n))$ with $K_n=o(n)$. The required product bound is

$$
 (r_nK_n)^2(1+\log\log(n/K_n))=o(n^2\log(n/K_n)).
$$

For the selection problem above, put $g(u)=u^2(1+\log u)$. [Variation.necessary](Erdos917/VariationLog.lean) proves

$$
 \log(n/k)<(10000+5L)\,g\left(1+\frac{35840 L^2 m k}{n}\right).
$$

[Variation.independent](Erdos917/VariationIndependent.lean) uses two deterministic changes of the maximizing weights. The [first change](Erdos917/VariationInsert.lean) inserts a vertex into the independent set and drops the weights on its closed neighborhood. The [second change](Erdos917/VariationShift.lean) increases weights on one group of neighbors and decreases them on another. The same weighted triples appear in a [lower bound](Erdos917/VariationLower.lean) and an [upper bound](Erdos917/VariationUpper.lean). Comparing the two leaves only triangles with more than one charge in the error term. The price parameter $t$ can be chosen independently of the number of classes.

## An independent set forced by four anchors

Choose four vertices spanning a clique in the screened graph $F$. Let $S_4$ be the sum of their missing degrees $\ell_x=n-d_F(x)$, counting each vertex itself. The [four-clique estimates](Erdos917/MissCost.lean) give a set $H$ independent in $G$ satisfying

$$
 |H|\ge 5n-3S_4-16,\qquad \ell_z\ge 9n-5S_4-28\quad(z\in H).
$$

When $S_4\le1.64n$, for instance, this gives at least $0.08n-16$ vertices of degree at most $0.20n+28$ in $F$. [Two estimates at a triangle](Erdos917/MissTriangle.lean) account for the possible overlap of these sets as the fourth vertex varies. See the [proof guide](THEOREMS.md#independent-sets-from-four-anchors) for the hypotheses and the cost inequalities.

## A common partial four-coloring

For the same four anchors, let $C$ and $D$ count the vertices missing exactly three and all four anchors in $F$, respectively. [`four_colorable_part`](Erdos917/FrameSize.lean) finds an induced four-colorable subgraph of $G$ after deleting at most

$$
 4S_4-7n+2C+4D+12
$$

vertices. In particular this is $o(n)$ if $S_4\le7n/4+o(n)$ and $C+D=o(n)$. The [proof guide](THEOREMS.md#combining-different-deletion-colorings) explains why labels inferred from different deletions can be used together, and how [repeated contacts](Erdos917/RepeatRows.lean) further restrict neighborhoods near equality.

## A different choice of triangle

Pick a vertex $a$ of minimum cost $c_x=n-d_F(x)+4$. Among all edges in its neighborhood choose $bc$ of minimum endpoint sum, with $c_b\le c_c$. Every edge $xy$ inside $W=N_F(a)\setminus N_F(b)$ then satisfies

$$
 (c_x-c_b)+(c_y-c_b)\ge c_c-c_b.
$$

A vertex of $W$ can have cost below $c_b$. [The compensation estimate](Erdos917/PivotReserve.lean) pays for this loss using the common neighbors of $a$ and a cheapest neighbor of $a$. [The proof guide](THEOREMS.md#an-edge-of-minimum-cost-inside-a-neighborhood) explains the resulting bound and a [four-clique refinement](Erdos917/PivotTangent.lean). These are local inequalities. The coefficient $0.3021$ above comes from the earlier greedy selection.

## Forced colors and simple paths

[Comparing three deletion colorings](Erdos917/OverlayCritical.lean) produces a simple path when two of the colorings agree on a replacement for the third coloring's conflicting endpoint. The path follows forced color changes until the other two colorings disagree. [The proof guide](THEOREMS.md#comparing-three-deletion-colorings) gives the precise hypotheses and an exact criterion for when intersections of two-element lists force a color.

## One-sided rank and private sets

[One fitted shore](Erdos917/ColumnPairs.lean) now suffices to count bridges with a represented incidence. The other shore needs only a bound on private sets. Applying the estimate in both directions gives [a conditional quarter bound](Erdos917/ColumnLimit.lean) using the product of the two residual bounds. [The guide](THEOREMS.md#one-sided-rank-and-private-sets) explains which incidences are represented and what remains to be proved.

## Density bounds for certified rectangles

In a bipartite graph with shores $X,Y$, mark edges that are bridges in at least one rectangle from two given families of witnesses. Suppose the number of left witnesses is asymptotic to $|X|$, the number of right witnesses is asymptotic to $|Y|$, both shores grow, and [private sets](THEOREMS.md#density-bounds-for-certified-rectangles) on each shore have sublinear size there. [The limiting density of marks](Erdos917/GradeLimit.lean) is at most $\sqrt{1/2}$. [The two general inequalities](Erdos917/GradeDensity.lean) also allow other witness ratios. These bounds concern the marked fraction of a rectangle. They do not change the unconditional upper bound for the entire graph.

## A sampling test at triangles

[The two-star estimate](Erdos917/RouteSampling.lean) samples two groups of representatives in each left witness. It counts uncovered columns and pairs of representatives without a common neighbor in a right witness. [The combined theorem](Erdos917/RouteLimit.lean) gives an additional necessary condition on dense examples at all three corners of many triangles. [The guide](THEOREMS.md#sampling-two-stars-of-representatives) gives the formula and the remaining hypothesis.

## High minimum degree subsets

Suppose the largest induced matching in the six-critical graph has size $o(n)$. Fix $\eta>0$. Every subset $S$ with minimum internal degree at least $(1/2+\eta)|S|$ can be made three-colorable by deleting $o(n)$ vertices. [The deletion theorem](Erdos917/RegionCritical.lean) keeps all original edges between the surviving vertices. [The size theorem](Erdos917/RegionStrict.lean) gives $|S|<(0.79-c_\eta)n$ for a fixed $c_\eta>0$ and all sufficiently large $n$, with no coloring assumption on $S$.

[The proof guide](THEOREMS.md#high-minimum-degree-subsets) gives the constants, the spindle argument, the treatment of odd walks and the [tripartite estimate](Erdos917/ProfileTripartite.lean). The 79 percent figure is a vertex fraction.

## Individual witness prices

The [priced bridge estimate](Erdos917/TollMissing.lean) allows the cost of a right witness to vary with the witness. It also permits different weights on entries of the same column. [The guide](THEOREMS.md#individual-witness-prices) gives the finite inequality and its consequence for bounded real weights.

## Two degree bounds for the same bridge

Suppose $A,B,C$ are the independent parts of a high minimum degree core with $a=|A|$, $|B|=a(1+q-\theta)$, $|C|=a(q+\theta)$ and $0<q\le\theta\le1/2$. If $B,C$ miss at most $a^2q\theta$ pairs, the [finite bridge theorem](Erdos917/ProfilePriced.lean) gives two external witnesses for each eligible edge between $A$ and $B$. Their degrees are bounded by the two missing degrees at the edge, up to the error allowance. [The guide](THEOREMS.md#two-degree-bounds-for-the-same-bridge) gives the exact assumptions and a stronger test for individual rows.

[The two-price theorem](Erdos917/TollSum.lean) counts both payments on each marked edge. [The graph application](Erdos917/ProfileBothPrices.lean) adds the payments for all eligible edges, charging external witnesses according to their actual degrees. The [finite formulas](THEOREMS.md#from-missing-degrees-to-total-payments) include the private set errors.

## Common neighbors and smaller rectangles

The same certificate follows when every two vertices of $B$ have more than $r$ common neighbors in $C$. The [common neighbor theorem](Erdos917/ProfileCommon.lean) proves that the degree margins suffice when $|A|\le |B|+r$. For other sizes, a [pair of missing degree thresholds](Erdos917/ProfileAverage.lean) controls the cost of restricting the column set. The [guide](THEOREMS.md#common-neighbors-and-smaller-rectangles) explains how to charge the full degrees after this restriction.

## Payment for a contact in the largest part

The [uniform core theorem](Erdos917/ProfileAllCores.lean) bounds the total cost of external witnesses with a contact in $A$ by the sum of their degree deficits plus an explicit error. Its [path estimate](Erdos917/ProfilePathCost.lean) works with a single such contact. The [guide](THEOREMS.md#payment-for-a-contact-in-the-largest-part) states the induced matching condition and the allowed number of missing pairs.

## Simultaneous payments in three parts

The [three-part bound](Erdos917/ProfileThreeFunds.lean) charges witnesses in the largest part and on selected subsets of the two other parts to one sum of degree deficits. A [test using missing degrees](Erdos917/ProfilePathTails.lean) certifies the required counts of walks of length three. The [guide](THEOREMS.md#simultaneous-payments-in-three-parts) explains when the coefficient of the sum can be one.

## Fixed subsets for all ordinary deletions

When $2M_{BC}<|A|^2\theta(1-\theta)$, [two fixed subsets](Erdos917/ProfileAnchors.lean) have consistent principal colors in every normalized deletion. The [guide](THEOREMS.md#fixed-subsets-for-all-ordinary-deletions) gives size bounds and the consequences for external contacts.

## A frequency cutoff for reversed colors

For the same two subsets, [a frequency cutoff](Erdos917/ProfileFrequency.lean) controls how much is lost when the colors on the exceptional vertices vary with the deletion. A [positive request](Erdos917/ProfileVoteCharge.lean) certifies a bridge with both blocking vertices outside the three parts. The [guide](THEOREMS.md#a-frequency-cutoff-for-reversed-colors) gives the weighted bound and the assumptions on the deletion colorings.

## Four-cliques with one retained center

For a four-clique with the three edges at one center retained, the [outside color estimate](Erdos917/RayCost.lean) bounds the number of vertices outside that neighborhood using a noncentral anchor color. The [guide](THEOREMS.md#an-outside-color-count-for-a-four-clique) explains the relation to Seijo's Theorem R and the supplementary estimates for matchings.

## Two samples at a retained four-clique

The [seven-vertex test](Erdos917/SampleFour.lean) estimates repeated contacts using only the edges of the retained graph. The [guide](THEOREMS.md#testing-repeated-contacts-with-two-samples) explains the choice of weights and the finite error term.

## A choice of witness degree thresholds

A [missing-pair bound](Erdos917/BudgetProduct.lean) lets one reduce the maximum degree of the witnesses counted on each side. The [guide](THEOREMS.md#counting-only-low-degree-witnesses) gives the tradeoff and the two endpoints.

## An exact bound from two matchings

For two shores of a retained triangle, [the matching theorem](Erdos917/BudgetShore.lean) gives at least $ij$ missing pairs for the two maximum reserves $i,j$ in Seijo's Theorem F. The [guide](THEOREMS.md#an-exact-missing-pair-bound-with-internal-matchings) gives the definition, the finite improvement, and a version with adjustable degree limits.

## A sum over common neighbors

At the same triangle, the [total deficit](Erdos917/BudgetTriangle.lean) in missing degrees over all common neighbors is at most the reserve minus the cover size. The [guide](THEOREMS.md#total-deficit-over-common-neighbors-of-a-triangle) explains how a single witness gives this bound.

## Nonbipartite intersections

A [pairwise condition](Erdos917/BudgetOdd.lean) on common neighborhoods forces the same color at every other vertex in a set after a deletion. The [guide](THEOREMS.md#nonbipartite-intersections) gives the size bounds and the hypotheses.

## Overlapping external matchings

The [joint deficit estimate](Erdos917/BudgetFiveTotal.lean) takes a vertex used by two matchings together with its two mates. The [guide](THEOREMS.md#one-vertex-used-in-two-matchings) explains the five-cycle argument.

### Distinct changes of color after deleting edges at a center

For any choice of normalized deletion colorings at a retained center of a four-clique, each tested target receives a distinct change to a noncentral anchor color in its own deletion. This allows counting only the colors that can occur. The same estimate includes private edges and vertices with repeated contacts outside the neighborhood.

[Hall condition](Erdos917/RayMoves.lean) · [Changes](Erdos917/RaySwitch.lean) · [Counts](Erdos917/RaySpace.lean) · [List bound](Erdos917/RayListCost.lean) · [Excluded colors](Erdos917/RayBarred.lean) · [Forced colors](Erdos917/RayForced.lean) · [Outside contacts](Erdos917/RaySpare.lean) · [Joint bound](Erdos917/RayJoint.lean)

## Two charges from independent neighborhoods

At a retained triangle, let $q_A,q_B$ count the vertices on each shore whose neighbors on the other shore form an independent set. With cover sizes $k,\ell$, admissible reserves $i,j$ and rate $\theta$, the missing pairs satisfy

$$
 M_G(A,B)+2k\ell\ge\theta(i-k)(j-\ell)+kq_B+\ell q_A.
$$

The [guide](THEOREMS.md#counting-independent-neighborhoods-on-the-opposite-shore) explains the terms and a second estimate using only counts in the retained graph.

[Restricted degree tests](Erdos917/BudgetWindow.lean) · [Rank calculation](Erdos917/BudgetWindowRank.lean) · [Induction](Erdos917/BudgetQuietStep.lean) · [Product](Erdos917/BudgetQuietProduct.lean) · [Private neighbors](Erdos917/BudgetActiveCount.lean) · [Quadratic test](Erdos917/BudgetQuietTest.lean)

## Per-column estimates for deletion colorings

For a target rectangle with the stated color and degree margins, a [selection of exceptional rows](Erdos917/ProfileContactCut.lean) gives a [bound on total requests](Erdos917/ProfileContactRequest.lean) and a [weighted bridge estimate](Erdos917/ProfileContactBound.lean). The [guide](THEOREMS.md#choosing-exceptional-rows-at-each-column) explains the two selections and the [affine row weights](THEOREMS.md#affine-weights-for-variable-requests). These are conditional estimates.

## Common rows at an internal edge

[Pair and triangle estimates](Erdos917/BudgetContactUnion.lean) count missing vertices once even when several neighborhoods overlap. A [weighted test](Erdos917/BudgetThirdUnion.lean) allows a third vertex to vary at a matching link. The [guide](THEOREMS.md#counting-common-rows-at-a-matched-edge) also describes the [common nonneighbor bounds](Erdos917/BudgetRowPair.lean) at each row of the intersection.

## Testing rows and witness lists

A [row criterion](Erdos917/ProfileRestore.lean) recovers both color restrictions from either missing degree. On a rectangle satisfying the required margins, a [scaled selection](Erdos917/ProfileScaledCut.lean) imposes [two degree tests](Erdos917/ProfileNarrowList.lean) on right witnesses. The guide gives [the hypotheses and list estimates](THEOREMS.md#two-degree-tests-for-one-list) and an alternative [product bound with square root weights](THEOREMS.md#square-root-weights-for-variable-requests).

## Oriented rows and cuts of a rectangle

The [degree estimates](Erdos917/ProfileGoodPayment.lean) use rows on which deletion colors have a consistent order. They also identify an [independent set](Erdos917/ProfileGoodSeparate.lean). See [the precise thresholds](THEOREMS.md#using-only-the-rows-with-a-consistent-color-order).

In the separate problem of counting marked bridges, two columns can share a coordinate when they agree on every relevant cut. The [count after removing marks](Erdos917/ColumnActual.lean) and [row estimate](Erdos917/ColumnCutRows.lean) explain how such agreement limits the number of marks. See [the two bounds](THEOREMS.md#counting-classes-of-columns-separated-by-cuts).

## Conflict patterns on both shores

Write $m$ for the induced matching number after deleting $o(n)$ vertices. When $m^2=o(n\log n)$, a fixed positive excess over one quarter forces [large directed graphs of conflicts](Erdos917/ColumnTwinLimit.lean) on both shores of a single rectangle. See [the size bounds and the extra hypothesis needed for the upper bound](THEOREMS.md#a-forced-pattern-when-the-matching-number-squared-is-small).

## A smaller finite threshold for induced matchings

The [finite bound](Erdos917/VariationFinite.lean) uses the induced matching numbers before and after deleting a small set of vertices. A [two-set inequality](Erdos917/VariationTrade.lean) lowers the logarithmic threshold. See [the exact test and its hypotheses](THEOREMS.md#a-smaller-finite-threshold-for-matching-bounds).

## Paying for all three sets of contacts

Under a small induced matching bound and explicit hypotheses on a three-part core, [the total payment theorem](THEOREMS.md#paying-for-all-three-sets-of-contacts) controls the three full lists at once. The [choice of retained vertices](Erdos917/ProfileMatchingCharge.lean) works before the core is specified.

## Two contacts in a three-part core

Under the [simultaneous deletion tests and degree assumptions](THEOREMS.md#separating-single-contacts-in-a-three-part-core), a vertex with enough neighbors in the largest part [cannot touch both smaller parts](Erdos917/ProfileShoreJoined.lean) if the number of missing pairs between them is small enough.

## Counting missing pairs in a split

[Four disjoint rectangles](Erdos917/ProfileResidualCorners.lean) give an [extra cost for a split](THEOREMS.md#four-rectangles-for-one-split). The resulting threshold applies to all normalized deletions at a given row, including those with an outside endpoint. [One choice of column](THEOREMS.md#one-column-for-both-estimates) bounds a weighted loss on one part and the number of missing pairs on the other.

## Common exceptional sets and weighted bounds

The [same two sets](THEOREMS.md#one-choice-of-sets-for-all-deletions) work for every normalized deletion at a row in the largest part under a [weaker missing-pair hypothesis](Erdos917/ProfileCommonRange.lean). If one column accounts for a large loss on a small set of rows, [two estimates for weighted entries](THEOREMS.md#two-estimates-for-weighted-entries) explain how to use the resulting variance.

## Which columns need a discount

A [degree test](Erdos917/ProfileColumnVacancy.lean) gives full color restrictions on many columns. The [joint count](THEOREMS.md#columns-that-require-a-discount) controls the other columns with the missing pairs between the two retained sets. A separate [path argument and payment estimate](THEOREMS.md#remaining-charges-on-a-second-list) bounds the part of a second witness list still to be paid for.

## The one-third condition for the common sets

With a positive extra margin in the row degrees, [the selection theorem](Erdos917/ProfileThird.lean) now includes $q/\theta=1/3$ when there are at most $a^2q$ missing pairs between the two smaller parts. The [contact estimates](THEOREMS.md#opposite-exclusions-at-all-targets) explain how opposite color exclusions limit the cost of the three charges. The ratio concerns the dimensions of the core.

## A uniform bound for three prices

For sufficiently small induced matching ratio and the [specified core hypotheses](THEOREMS.md#three-prices-on-one-pair-of-sets), [one retained set](Erdos917/ProfileThirdMatching.lean) works for every eligible core. The same exceptional sets serve both smaller parts at every outside vertex. The sum of the three prices is at most the total degree deficit plus an arbitrarily small quadratic error.

## Verification

Use Lean and mathlib v4.33.1. Run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) reports the axioms used by the listed theorems. The library entry point is [Erdos917.lean](Erdos917.lean).
