import Erdos917.CentralBounds
import Erdos917.CentralLinked

/-!
# Weighted rows and joint remainder prices
-/

namespace Erdos917.Slots.Expanded
noncomputable section

def centralBase (p : Prices) (ks : List ℕ) : Rows where
  lines := (program ⟨p.degree,[]⟩).lines
  bounds := (program ⟨p.degree,[]⟩).bounds ++ ks.map weighted ++ [chainRest] ++
    residuals p 0 ++ residuals p 1 ++ residuals p 2

end
end Erdos917.Slots.Expanded

namespace Erdos917.Accounts
open SimpleGraph Slots Slots.Expanded
open scoped Classical

variable {τ : ℕ} {t : Data} {x y z : Loss} {w L R : ℝ}

theorem CentralSplit.base_valid (c : CentralSplit τ t x y z w L R)
    (p : Prices) (ks : List ℕ) :
    (centralBase p ks).Valid (t.expanded x y z) := by
  have h := c.old
  have base := h.valid_all ⟨p.degree,[]⟩
  refine ⟨base.1,?_⟩
  simp only [centralBase,List.forall_mem_append]
  refine ⟨⟨⟨⟨⟨base.2,?_⟩,?_⟩,h.viewA.residual_rows c.dual.first p⟩,
    h.viewB.residual_rows c.dual.second p⟩,h.viewD.residual_rows c.dual.third p⟩
  · intro e he
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp he
    exact h.weighted_row c.joint k
  intro e he
  obtain rfl := List.mem_singleton.mp he
  exact (mul_nonneg (by norm_num) (sub_nonneg.mpr h.retain)).trans (h.chain_rest c.chain)

theorem CentralSplit.bills (c : CentralSplit τ t x y z w L R) (b : Wide) (m : ℕ)
    (pay : 0 ≤ b.eval (t.expanded x y z) + m*(t.left-w)) :
    ∀ r ∈ withBills b m, 0 ≤ r.eval (t.expanded x y z) := by
  have h := c.old
  have pos : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  simp only [withBills,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,Form.eval_add,Form.eval_scale,eval_widen,t.low,h.balance_eq]
  norm_num only [Nat.cast_ofNat]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [pay,mul_le_mul_of_nonneg_left h.reach_rest pos]
  · linarith only [pay,mul_le_mul_of_nonneg_left h.service_rest pos]
  · linarith only [pay,mul_le_mul_of_nonneg_left (h.chain_rest c.chain) pos]
  linarith only [pay,mul_nonneg pos h.non]

theorem CentralSplit.outside_rows (c : CentralSplit τ t x y z w L R) (k h : ℕ) :
    ∀ r ∈ rateOutsideRowsAt τ k h, 0 ≤ r.eval (t.expanded x y z) := by
  have a := c.old.viewA.rate_outside_term c.old.second c.split.left k h
  have b := c.old.viewB.rate_outside_term c.old.first c.split.right k h
  have pos : 0 ≤ (↑(4000000*k*h*h : ℕ) : ℝ) := Nat.cast_nonneg _
  have costs := mul_le_mul_of_nonneg_left c.split.combined pos
  simp only [rateOutsideRowsAt,List.forall_mem_append]
  refine ⟨⟨c.bills _ _ ?_, c.bills _ _ ?_⟩,c.bills _ _ ?_⟩
  · linarith only [costs,a,mul_nonneg pos c.split.nonRight]
  · linarith only [costs,b,mul_nonneg pos c.split.nonLeft]
  rw [Form.eval_add]
  linarith only [costs,a,b]

end Erdos917.Accounts
