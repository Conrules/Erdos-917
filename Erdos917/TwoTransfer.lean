import Erdos917.TwoProgram

/-!
# From two target sets to the six-critical density problem
-/

namespace Erdos917.Accounts
open SimpleGraph Slots Slots.Expanded
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}
    {t : Data} {x y z : Loss} {w : ℝ}

theorem Reserved.paired_bound {pr : Prices} {ks ps : List ℕ} {k : ℕ}
    (h : Reserved t x y z w) (j : JointBound t z) (f : Fan t x y w)
    (p : ChainPayment t w) (le : w ≤ t.left) (extra : PairedRows t x y z)
    (proof : Expanded.Proves (paired pr ks ps) k) :
    (k : ℝ)*(t.n*t.n) ≤ 10000*t.C :=
  proof _ h.bounded_all h.payable_all (h.paired_valid j f p le extra pr ks ps)

theorem paired_triangle (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5)
    (scr : Screened G F) (big : 60 ≤ (Fintype.card V : ℝ))
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2) :
    ∃ (t : Data) (x y z : Loss) (w : ℝ), Reserved t x y z w ∧ JointBound t z ∧ Fan t x y w ∧
      ChainPayment t w ∧ w ≤ t.left ∧ PairedRows t x y z ∧ t.n = (Fintype.card V : ℝ)+2 ∧
      t.C = totalCost F 4 + 2*cost F 4 c := by
  have p := h.toAnchorTriple
  have q := p.rotate
  have r := q.rotate
  obtain ⟨m₁,b₁,q₁,u₁⟩ := p.data crit scr.narrow scr.le
  obtain ⟨m₂,b₂,q₂,u₂⟩ := q.data crit scr.narrow scr.le
  obtain ⟨m₃,b₃,q₃,u₃⟩ := r.data crit scr.narrow scr.le
  have lo : totalCost F 4 < 0.398*(Fintype.card V : ℝ)^2 := by
    linarith only [low,sq_nonneg (Fintype.card V : ℝ)]
  refine ⟨_,_,_,_,_,reserved_of_shores h crit scr big low u₁ u₂ u₃,
    joint_of_shores h crit scr.toCoupled scr.le lo u₁ u₂ u₃,
    fan_of_shores h crit scr low u₁ u₂,chain_payment p crit scr.toCoupled scr.le _ _ _ _ _ _ _ _ _,
    ?_,paired_of_shores p crit scr.narrow scr.le u₁ u₂ u₃,rfl,rfl⟩
  rw [data_left]
  exact le_add_of_nonneg_left h.exterior_nonneg

universe u

theorem paired_program_cost {prices : Expanded.Prices} {ks ps : List ℕ} {k : ℕ} {D : ℝ} (proof : Expanded.Proves (paired prices ks ps) k)
    (lo : 0.3 ≤ D) (hi : D ≤ 0.3949) (coef : 10000*D ≤ (k : ℝ)) :
    ScreenedTriangleCost.{u} D := by
  intro V _ G F a b c h crit scr big
  rcases lt_or_ge (totalCost F 4) (0.3949*(Fintype.card V : ℝ)^2) with low | enough
  · obtain ⟨t,x,y,z,w,ok,j,f,p,le,extra,n,C⟩ := paired_triangle h crit scr big low
    have bound := (mul_le_mul_of_nonneg_right coef (mul_self_nonneg t.n)).trans (ok.paired_bound j f p le extra proof)
    rw [n,C] at bound
    have low' : totalCost F 4 < 0.398*(Fintype.card V : ℝ)^2 := by
      linarith only [low,sq_nonneg (Fintype.card V : ℝ)]
    have pos : 0 < (Fintype.card V : ℝ) := by linarith only [big]
    linarith only [bound,h.last_bound low',pos,lo,mul_le_mul_of_nonneg_right lo pos.le]
  exact (mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans enough

end Erdos917.Accounts
