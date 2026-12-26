# Erdős problem 917(ii) in Lean 4

[Problem 917](https://www.erdosproblems.com/917) asks, in part, whether the maximum number of edges of an $n$-vertex six-critical graph is asymptotic to $n^2/4$. The six-color upper bound remains open. This repository contains partial results.

## Checked results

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

## Verification

Use Lean and mathlib v4.33.1. Run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) reports the axioms used by the listed theorems. The library entry point is [Erdos917.lean](Erdos917.lean).
