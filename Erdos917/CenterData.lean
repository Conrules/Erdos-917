import Erdos917.CenterView

/-!
# Realizing all three charges with the same exterior budget
-/

namespace Erdos917.Accounts
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}
    {x : Data} {P : ℝ}

theorem MatchesTriangle.center_data (h : MatchesTriangle G F a b c x)
    (t : AnchorTriple F a b c) (best : Cheapest F a b c)
    (crit : EdgeCritical G 5) (scr : Screened G F)
    (ab : cost F 4 a ≤ cost F 4 b) (bc : cost F 4 b ≤ cost F 4 c)
    (hp : ∀ z, P ≤ cost F 4 z) (total : x.C = centerCost F a) :
    CenterData x P (extraCost F (singleView F a b c) P)
      (extraCost F (singleView F b c a) P) (extraCost F (singleView F c a b) P) := by
  have bound := center_three hp a b c
  have rates := h.center_rates (P := P) t best crit scr total
  obtain ⟨m₁,b₁,q₁,m₂,b₂,q₂,m₃,b₃,q₃,u₁,u₂,u₃,eq⟩ := h
  let S := cost F 4 a+cost F 4 b+cost F 4 c
  constructor
  · rw [eq]
    exact view_charge t best crit scr hp u₂ u₃ le_rfl bc
      (Or.inr rfl) (Or.inl rfl) rfl m₁ b₁ q₁
  · rw [eq]
    have pay := view_charge t.rotate best.rotate crit scr hp u₃ u₁ (ab.trans bc)
      le_rfl (Or.inl rfl) (Or.inl rfl) (S := S) (by unfold S; ring) m₂ b₂ q₂
    rw [miss_rotate F a b c,common3_rotate F a b c] at pay
    exact pay
  · rw [eq]
    have pay := view_charge t.rotate.rotate best.rotate.rotate crit scr hp u₁ u₂
      le_rfl ab (Or.inl rfl) (Or.inr rfl) (S := S) (by unfold S; ring) m₃ b₃ q₃
    rw [miss_rotate F b c a,miss_rotate F a b c,common3_rotate F b c a,
      common3_rotate F a b c] at pay
    exact pay
  exact ⟨(add_le_add bound le_rfl).trans rates.service,
    (add_le_add bound le_rfl).trans rates.inactive,bound.trans rates.base⟩

end Erdos917.Accounts