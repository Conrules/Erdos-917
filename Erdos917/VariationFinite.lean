import Erdos917.VariationTable

/-!
# A necessary inequality for an excess of edges using both matching numbers
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

open Avoiding EdgeRows Rooted TraceFit

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {X Y B : Finset V}
  {P Q : V → V → Prop} {m k r s t : ℕ} {L K D δ ε : ℝ}


theorem DenseTable.necessary (h : DenseTable G X Y P m k L) (hL : 1 ≤ L)
    (n : 0 < Fintype.card V) (width : (k:ℝ) ≤ K)
    (one : 1 ≤ K) (scale : (Fintype.card V:ℝ) ≤ K^2) :
    Real.log ((Fintype.card V:ℝ)/K) <
      threshold L (1+35840*L^2*m*K/(Fintype.card V:ℝ)) :=
  sharp_necessary hL one (Nat.cast_nonneg _) n scale (Selector.clashes_sym G Y)
    (fun x => by simp [Draw.clashes])
    (fun x z => (Draw.clash_limit h.right x z).trans width) (Selector.all_samples h.left Y) h.dense

theorem sharp_edge [DecidableRel G.Adj] (crit : EdgeCritical G 5)
    (low : MatchingBound (without G B) m) (high : MatchingBound G k)
    (he : 0 < ε) (eq : δ = (ε/18)^3/6)
    (size : 1 < δ*Fintype.card V) (budget : 2*(B.card:ℝ) ≤ δ*Fintype.card V)
    (hL : 1 ≤ L) (wide : 4 ≤ L*δ) (width : 30*(k:ℝ) ≤ K)
    (one : 1 ≤ K) (scale : (Fintype.card V:ℝ) ≤ K^2)
    (pass : threshold L (1+35840*L^2*(30*(m:ℝ))*K/(Fintype.card V:ℝ)) ≤
      Real.log ((Fintype.card V:ℝ)/K)) :
    (G.edgeFinset.card:ℝ) < (1/4+ε)*(Fintype.card V:ℝ)^2 := by
  by_contra! dense
  have nz : 0 < Fintype.card V := by
    by_contra! zero
    norm_num [Nat.eq_zero_of_le_zero zero] at size
  obtain ⟨_,_,_,h⟩ := dense_table crit low high he eq size budget hL wide dense
  have test := h.necessary hL nz (K:=K) (by push_cast; exact width) one scale
  push_cast at test
  exact test.not_ge pass

end

end Erdos917.Variation
