import Erdos917.RateCapped
import Erdos917.LinkedTransfer

/-!
# Turning a certified triangle price and a quadratic bound into a density bound
-/

namespace Erdos917.Accounts
open SimpleGraph Slots Slots.Expanded
open scoped Classical

variable {τ : ℕ} {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}

theorem rate_capped_triangle (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5)
    (scr : Screened G F) (big : 2000000 ≤ (Fintype.card V : ℝ))
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2) (rate : TriangleRate F τ) :
    ∃ (t : Data) (x y z : Loss) (w L R : ℝ), RateLinked τ t x y z w L R ∧
      RateFlowSet τ t z L R ∧ t.n = (Fintype.card V : ℝ)+2 ∧
      t.C = totalCost F 4 + 2*cost F 4 c := by
  have p := h.toAnchorTriple
  obtain ⟨m₁,b₁,q₁,u₁⟩ := p.data crit scr.narrow scr.le
  obtain ⟨m₂,b₂,q₂,u₂⟩ := p.rotate.data crit scr.narrow scr.le
  obtain ⟨m₃,b₃,q₃,u₃⟩ := p.rotate.rotate.data crit scr.narrow scr.le
  exact ⟨_,_,_,_,_,_,_,rate_linked_of_shores h crit scr big low rate u₁ u₂ u₃,
    rate_flow_set h rate m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃,rfl,rfl⟩

universe u

theorem rate_capped_program_cost {prices : LinkedPrices} {ks : List (ℕ × ℕ)} {k : ℕ} {D : ℝ}
    (uniform : ∀ {W : Type u} [Fintype W] {G F : SimpleGraph W},
      EdgeCritical G 5 → Screened G F → totalCost F 4 < 0.3949*(Fintype.card W : ℝ)^2 →
        TriangleRate F τ)
    (proof : Expanded.Proves (rateCapped τ prices ks) k) (small : ∀ j ∈ prices.links, j ≤ 64)
    (lo : 0.3 ≤ D) (hi : D ≤ 0.3949) (coef : 10000*D ≤ (k : ℝ)) :
    LargeTriangleCost.{u} D := by
  intro V _ G F a b c h crit scr big
  rcases lt_or_ge (totalCost F 4) (0.3949*(Fintype.card V : ℝ)^2) with low | enough
  · obtain ⟨t,x,y,z,w,L,R,ok,flow,n,C⟩ := rate_capped_triangle h crit scr big low (uniform crit scr low)
    have val := proof _ ok.base.old.bounded_all ok.base.old.payable_all
      (ok.capped_valid flow prices small ks)
    have bound : 10000*D*(t.n*t.n) ≤ 10000*t.C :=
      (mul_le_mul_of_nonneg_right coef (mul_self_nonneg t.n)).trans val
    rw [n,C] at bound
    have low' : totalCost F 4 < 0.398*(Fintype.card V : ℝ)^2 := by
      linarith only [low,sq_nonneg (Fintype.card V : ℝ)]
    have pos : 0 < (Fintype.card V : ℝ) := by linarith only [big]
    linarith only [bound,h.last_bound low',pos,lo,mul_le_mul_of_nonneg_right lo pos.le]
  exact (mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans enough

end Erdos917.Accounts