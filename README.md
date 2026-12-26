# Erdős problem 917(ii) in Lean 4

[Problem 917](https://www.erdosproblems.com/917) asks, in part, whether the maximum number of edges of an $n$-vertex six-critical graph is asymptotic to $n^2/4$. The six-color upper bound remains open. This repository contains partial results.

## Checked results

* [Critical](Erdos917/Critical.lean) works with mathlib's `SimpleGraph`. For a graph of chromatic number $k+1$ whose every edge deletion is $k$-colorable, every such coloring identifies the deleted endpoints. Each endpoint has a neighbor of every color in the original graph. The module also assembles the witnesses simultaneously for all ordered edges. The definition permits isolated vertices.
* [Bridge](Erdos917/Bridge.lean) derives a bridge in a bipartite trace graph from an anchor triangle and six-criticality. A cut certificate excludes alternating bypasses of arbitrary length, including four-cycles.

## Verification

Use Lean and mathlib v4.33.1. Run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) reports the axioms used by the listed theorems. The library entry point is [Erdos917.lean](Erdos917.lean).
