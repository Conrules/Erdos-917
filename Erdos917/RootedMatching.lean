import Erdos917.RootedQuarter

/-!
# A finite quarter bound from an induced matching bound
-/

namespace Erdos917.Rooted
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} [Fintype V] [Nonempty V] {G F : SimpleGraph V} [DecidableRel F.Adj]
  {m : ℕ} {ε : ℝ}

theorem matching_cut (crit : EdgeCritical G 5) (le : F ≤ G)
    (matchings : MatchingBound G m) (pos : 0 < ε)
    (fit : 930*(m:ℝ)^2+2 ≤ ε^3*Fintype.card V) :
    let n := (Fintype.card V : ℝ)
    ∃ v : V, (∀ u, (outNbr F u).card ≤ (outNbr F v).card) ∧
      (F.edgeFinset.card : ℝ)+(((outNbr F v).card : ℝ)-n/2)^2 ≤ (1/4+ε/2)*n^2 ∧
      edits F (outNbr F v) (univ \ outNbr F v) + 3*(F.edgeFinset.card : ℝ) +
        3*(((outNbr F v).card : ℝ)-n/2)^2 ≤ (3/4+2*ε)*n^2 := by
  obtain ⟨v,_,best⟩ := exists_max_image univ (fun u => (outNbr F u).card) univ_nonempty
  have sub : outNbr F v ⊆ outNbr G v := fun _ hu =>
    (mem_outNbr G).mpr (le ((mem_outNbr F).mp hu))
  have cap (u : V) (_ : u ∉ outNbr F v) :
      ((outNbr F u).card : ℝ) ≤ (outNbr F v).card+ε*Fintype.card V :=
    (Nat.cast_le.mpr (best u (mem_univ u))).trans (le_add_of_nonneg_right (by positivity))
  have h : ((↑(30*m) : ℝ)^2+↑(30*m)+2) ≤ ε^3*Fintype.card V := by
    have sq : (m:ℝ) ≤ (m:ℝ)*m := by exact_mod_cast Nat.le_mul_self m
    push_cast
    linarith only [sq,fit]
  exact ⟨v,fun u => best u (mem_univ u),
    quarter crit le sub cap (fun _ _ => trace_of_matching crit matchings _) pos h⟩

theorem matching_upper (crit : EdgeCritical G 5) (le : F ≤ G)
    (matchings : MatchingBound G m) (pos : 0 < ε)
    (fit : 930*(m:ℝ)^2+2 ≤ ε^3*Fintype.card V) :
    (F.edgeFinset.card : ℝ) ≤ (1/4+ε/2)*(Fintype.card V : ℝ)^2 := by
  obtain ⟨_,_,cap,_⟩ := matching_cut crit le matchings pos fit
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans cap

end Erdos917.Rooted
