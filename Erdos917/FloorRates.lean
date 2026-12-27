import Erdos917.FloorJoint

/-!
# Three bounds on the same exterior reserve

The common-neighborhood charges are applied before any private
batch is charged. None of its excess is spent twice.
-/

namespace Erdos917.Accounts
open Finset SimpleGraph
open scoped Classical

noncomputable def Data.provision (t : Data) : ℝ :=
  t.u*(t.n-2*(t.sum+t.u-t.n)-(t.a.m+t.b.m+t.d.m)+t.u-t.d.c)

noncomputable def Data.unseen (t : Data) : ℝ :=
  t.u*(2*t.u+(t.a.q+t.b.q+t.d.q)-t.d.c)

structure FloorRates (t : Data) (P w : ℝ) : Prop where
  service : w+t.provision ≤ t.spare P
  inactive : w+t.unseen ≤ t.spare P
  base : w ≤ t.spare P

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V} {P : ℝ}

theorem MatchesTriangle.rates {x : Data} (h : MatchesTriangle G F a b c x)
    (t : AnchorTriple F a b c) (best : Cheapest F a b c)
    (crit : EdgeCritical G 5) (scr : Screened G F) (total : x.C = 0.3949*x.n^2) :
    FloorRates x P (floorPool F a b c P) := by
  obtain ⟨m₁,b₁,q₁,m₂,b₂,q₂,m₃,b₃,q₃,u₁,u₂,u₃,eq⟩ := h
  have prices := fun z hz => t.contact_prices crit scr.toCoupled scr.le u₁ u₂ u₃ (z := z) hz
  have bill (w : ℝ) (rate : ∀ z ∈ common3 F a b c, w ≤ cost F 4 z) :
      floorPool F a b c P + x.u*(w-x.d.c) ≤ x.spare P := by
    have bd := floor_pool_total (P := P) F a b c rate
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