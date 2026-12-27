import Erdos917.JointBound
import Erdos917.ReserveTransfer

/-!
# Adding the weighted shared-color inequalities to the program
-/

namespace Erdos917.Slots.Expanded
noncomputable section

def allowanceAB : Lin :=
  X 0 + X 4 - X 3 - weight - coverAt 0 - coverAt 1 - overlapAt 2

def massLine (k : ℕ) : Lin :=
  k • X 4 + radius 2 - costAt 1

def weighted (k : ℕ) : Wide :=
  if k = 0 then 0 else
    widen ((6*k) • balance -
      k • (X 4 * (6 • allowanceAB - 2 • radius 2 - 4 • costAt 1)) +
      massLine k * massLine k) - (2*k) • lost 2

def joint (pr : Prices) (ks : List ℕ) : Rows where
  lines := (reserved pr).lines
  bounds := (reserved pr).bounds ++ ks.map weighted

end
end Erdos917.Slots.Expanded

namespace Erdos917.Accounts
open SimpleGraph Slots Slots.Expanded
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}
    {t : Data} {x y z : Loss} {w : ℝ}

theorem Reserved.weighted_row (h : Reserved t x y z w) (j : JointBound t z) (k : ℕ) :
    0 ≤ (weighted k).eval (t.expanded x y z) := by
  unfold weighted
  split
  · exact le_rfl
  next nz =>
    simp only [allowanceAB,massLine,Form.eval_sub,Form.eval_add,Form.eval_scale,eval_widen,
      t.low,eval_product,h.balance_eq,t.X0,t.X3,t.X4,t.weight,h.first.cover,h.second.cover,
      h.third.over,h.viewD.rad,h.second.cost,h.viewD.f]
    push_cast
    have pos : 1 ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr nz
    have bound := j k pos
    unfold Data.jointAllowance at bound
    unfold Side.targets
    linarith only [bound]

theorem Reserved.joint_valid (h : Reserved t x y z w) (j : JointBound t z) (pr : Prices)
    (ks : List ℕ) : (joint pr ks).Valid (t.expanded x y z) := by
  have old := h.valid pr
  refine ⟨old.1,?_⟩
  simp only [joint,List.forall_mem_append]
  refine ⟨old.2,?_⟩
  intro r hr
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
  exact h.weighted_row j k

theorem Reserved.joint_cost {pr : Prices} {ks : List ℕ} {k : ℕ}
    (h : Reserved t x y z w) (j : JointBound t z)
    (proof : Expanded.Proves (joint pr ks) k) :
    (k : ℝ)*(t.n*t.n) ≤ 10000*t.C :=
  proof _ h.bounded_all h.payable_all (h.joint_valid j pr ks)

theorem joint_triangle (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5)
    (scr : Screened G F) (big : 60 ≤ (Fintype.card V : ℝ))
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2) :
    ∃ (t : Data) (x y z : Loss) (w : ℝ), Reserved t x y z w ∧ JointBound t z ∧ t.n = (Fintype.card V : ℝ)+2 ∧
      t.C = totalCost F 4 + 2*cost F 4 c := by
  have p := h.toAnchorTriple
  have q := p.rotate
  have r := q.rotate
  obtain ⟨m₁,b₁,q₁,u₁⟩ := p.data crit scr.narrow scr.le
  obtain ⟨m₂,b₂,q₂,u₂⟩ := q.data crit scr.narrow scr.le
  obtain ⟨m₃,b₃,q₃,u₃⟩ := r.data crit scr.narrow scr.le
  have lo : totalCost F 4 < 0.398*(Fintype.card V : ℝ)^2 := by
    linarith only [low,sq_nonneg (Fintype.card V : ℝ)]
  exact ⟨_,_,_,_,_,reserved_of_shores h crit scr big low u₁ u₂ u₃,
    joint_of_shores h crit scr.toCoupled scr.le lo u₁ u₂ u₃,rfl,rfl⟩

universe u

theorem joint_program_cost {prices : Expanded.Prices} {ks : List ℕ} {k : ℕ} {D : ℝ} (proof : Expanded.Proves (joint prices ks) k)
    (lo : 0.3 ≤ D) (hi : D ≤ 0.3949) (coef : 10000*D ≤ (k : ℝ)) :
    ScreenedTriangleCost.{u} D := by
  intro V _ G F a b c h crit scr big
  rcases lt_or_ge (totalCost F 4) (0.3949*(Fintype.card V : ℝ)^2) with low | enough
  · obtain ⟨t,x,y,z,w,ok,j,n,C⟩ := joint_triangle h crit scr big low
    have bound := (mul_le_mul_of_nonneg_right coef (mul_self_nonneg t.n)).trans (ok.joint_cost j proof)
    rw [n,C] at bound
    have low' : totalCost F 4 < 0.398*(Fintype.card V : ℝ)^2 := by
      linarith only [low,sq_nonneg (Fintype.card V : ℝ)]
    have pos : 0 < (Fintype.card V : ℝ) := by linarith only [big]
    linarith only [bound,h.last_bound low',pos,lo,mul_le_mul_of_nonneg_right lo pos.le]
  exact (mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans enough

end Erdos917.Accounts
