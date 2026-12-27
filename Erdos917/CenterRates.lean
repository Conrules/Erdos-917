import Erdos917.CenterBudget

/-!
# Three upper bounds for the exact reserve
-/

namespace Erdos917.Accounts
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V} {P : ℝ}

theorem MatchesTriangle.center_rates {x : Data} (h : MatchesTriangle G F a b c x)
    (t : AnchorTriple F a b c) (best : Cheapest F a b c)
    (crit : EdgeCritical G 5) (scr : Screened G F) (total : x.C = centerCost F a) :
    FloorRates x P (centerPool F a b c P) := by
  obtain ⟨m₁,b₁,q₁,m₂,b₂,q₂,m₃,b₃,q₃,u₁,u₂,u₃,eq⟩ := h
  have prices := fun z hz => t.contact_prices crit scr.toCoupled scr.le u₁ u₂ u₃ (z := z) hz
  have bill (w : ℝ) (rate : ∀ z ∈ common3 F a b c, w ≤ cost F 4 z) :
      centerPool F a b c P + x.u*(w-x.d.c) ≤ x.spare P := by
    have bd := center_total (P := P) F a b c rate
    unfold Data.spare
    rw [total,eq]
    simp only [graphData,side,extraCost_eq] at bd ⊢
    linarith only [bd]
  constructor
  · apply bill
    intro z hz
    rw [eq]
    exact (prices z hz).1
  · apply bill
    intro z hz
    rw [eq]
    exact (prices z hz).2
  have use := bill x.d.c (by rw [eq]; exact best.common t)
  simpa only [sub_self,mul_zero,add_zero] using use

end Erdos917.Accounts