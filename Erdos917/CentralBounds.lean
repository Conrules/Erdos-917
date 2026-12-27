import Erdos917.CentralBudget

/-!
# Upper bounds for the unspent exterior amount
-/

namespace Erdos917.Accounts
open SimpleGraph Slots Slots.Expanded
open scoped Classical

variable {τ : ℕ} {t : Data} {x y z : Loss} {w L R : ℝ}

theorem CentralBudget.reach_rest (h : CentralBudget t x y z w) :
    t.left-w ≤ remainingReach.eval (t.expanded x y z) := by
  simp only [remainingReach,Form.eval_add,Form.eval_sub,Form.eval_scale,eval_widen,
    t.low,eval_product,h.balance_eq,t.X3,t.X4,h.first.off,h.second.off,h.third.off,
    h.viewA.f,h.viewB.f,h.viewD.f]
  push_cast
  linarith only [h.reach]

theorem CentralBudget.service_rest (h : CentralBudget t x y z w) :
    t.left-w ≤ remainingService.eval (t.expanded x y z) := by
  simp only [remainingService,Form.eval_add,Form.eval_sub,Form.eval_scale,eval_widen,
    t.low,eval_product,h.balance_eq,t.X0,t.X3,t.X4,t.weight,h.first.cover,h.second.cover,
    h.third.cover,h.viewA.g,h.viewB.g,h.viewD.g]
  push_cast
  linarith only [h.supply]

theorem CentralBudget.both_bills (h : CentralBudget t x y z w) (b : Wide) (m : ℕ)
    (pay : 0 ≤ b.eval (t.expanded x y z) + m*(t.left-w)) :
    ∀ r ∈ twoBills b m, 0 ≤ r.eval (t.expanded x y z) := by
  simp only [twoBills,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,Form.eval_add,Form.eval_scale]
  have pos : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  exact ⟨pay.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h.service_rest pos)),
    pay.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h.reach_rest pos))⟩

theorem CentralBudget.weighted_row (h : CentralBudget t x y z w) (j : JointBound t z) (k : ℕ) :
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

theorem CentralBudget.chain_rest (h : CentralBudget t x y z w) (p : ChainPayment t w) :
    7*(t.left-w) ≤ chainRest.eval (t.expanded x y z) := by
  simp only [chainRest,eval_widen,t.low,Form.eval_sub,Form.eval_scale,eval_product,
    h.balance_eq,t.X0,t.X3,t.X4,t.X5,t.total]
  push_cast
  unfold ChainPayment at p
  linarith only [p]

end Erdos917.Accounts
