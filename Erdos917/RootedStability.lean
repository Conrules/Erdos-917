import Erdos917.RootedCut

/-!
# A local quarter bound with a simultaneous edit estimate
-/

namespace Erdos917.Rooted
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} [DecidableRel F.Adj]
  {H B : Finset V} {v : V} {m : ℕ} {d t : ℝ}

omit [DecidableRel F.Adj] in
theorem local_arcs (crit : EdgeCritical G 5) (le : F ≤ G)
    (sub : H ⊆ outNbr G v) (small : ∀ y ∈ H, TraceBound G (within G H y) m)
    (pos : 0 < d) (fit : ((m:ℝ)^2+m+2)*(H.card : ℝ)^2 ≤ d^3) :
    internalArcs F H ≤ (H.card : ℝ)*d := by
  apply (arcs_mono le H).trans
  rw [← internal_degree_sum]
  exact local_bound crit sub small pos fit

theorem local_stability (crit : EdgeCritical G 5) (le : F ≤ G)
    (dis : Disjoint H B) (full : H ∪ B = univ)
    (avg : degreeSum F B ≤ (H.card : ℝ)*B.card+t)
    (sub : H ⊆ outNbr G v) (small : ∀ y ∈ H, TraceBound G (within G H y) m)
    (pos : 0 < d) (fit : ((m:ℝ)^2+m+2)*(H.card : ℝ)^2 ≤ d^3) :
    let n := (Fintype.card V : ℝ)
    let h := (H.card : ℝ)
    (F.edgeFinset.card : ℝ)+(h-n/2)^2 ≤ n^2/4+(h*d+t)/2 ∧
    edits F H B + 3*(F.edgeFinset.card : ℝ)+3*(h-n/2)^2 ≤
      3*n^2/4+2*(h*d+t) := by
  dsimp only
  have cap := local_arcs crit le sub small pos fit
  obtain ⟨size,edit⟩ := cut_estimates dis full avg
  have ar : ((arcs F).card : ℝ) = 2*(F.edgeFinset.card : ℝ) := by exact_mod_cast arcs_edges F
  rw [← parts_size dis full]
  constructor
  · linarith only [size,ar,cap]
  linarith only [edit,ar,cap]

end Erdos917.Rooted
