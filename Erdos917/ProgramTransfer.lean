import Erdos917.AccountEntries
import Erdos917.FromTriangle
import Erdos917.CoupledTransfer

/-!
# From the initial quadratic system to a graph theorem

The two-unit shift in the number of vertices absorbs the extra
twice-the-third-cost term when the desired coefficient is at
least 0.3 and the original total cost is small.
-/

namespace Erdos917.Accounts
open Slots SimpleGraph
open scoped Classical

variable {t : Data}

theorem Sound.balance_eq (h : Sound t) : balance.eval t.values = t.left := by
  unfold balance
  simp only [Form.eval_sub,Form.eval_add,eval_product,h.third.over]
  rfl

theorem Sound.valid (h : Sound t) : initial.Valid t.values := by
  constructor
  · simp only [initial,List.forall_mem_append]
    refine ⟨⟨⟨?_,h.first.lines h.a⟩,h.second.lines h.b⟩,h.third.lines h.d⟩
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
      Form.eval_sub,t.X0,t.X1,t.X2,t.X3,t.X4,t.X5]
    exact ⟨h.u0.trans h.un,h.a.positive.le,sub_nonneg.mpr h.ab,sub_nonneg.mpr h.bd,
      h.u0,h.z0,by linarith only [h.room]⟩
  simp only [initial,List.forall_mem_append]
  refine ⟨⟨⟨?_,h.first.bounds h.second h.a h.abPair⟩,h.second.bounds h.third h.b h.bdPair⟩,
    h.third.bounds h.first h.d h.daPair⟩
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    Form.eval_sub,Form.eval_scale,eval_product,t.X0,t.X3,t.X4,t.X5,t.total,h.balance_eq]
  push_cast
  exact ⟨h.baseline,h.common⟩

theorem Sound.cost {k : ℕ} (h : Sound t) (proof : Proves initial k) :
    (k : ℝ)*(t.n*t.n) ≤ 10000*t.C :=
  proof t.values h.bounded h.payable h.valid

universe u

theorem cost_of_program {k : ℕ} {D : ℝ} (proof : Proves initial k)
    (lo : 0.3 ≤ D) (hi : D ≤ 0.398) (coef : 10000*D ≤ (k : ℝ)) :
    CoupledTriangleCost.{u} D := by
  intro V _ G F a b c h crit pair le pos
  rcases lt_or_ge (totalCost F 4) (0.398*(Fintype.card V : ℝ)^2) with low | enough
  · obtain ⟨t,ok,n,C⟩ := from_triangle h crit pair le low
    have bound := (mul_le_mul_of_nonneg_right coef (mul_self_nonneg t.n)).trans (ok.cost proof)
    rw [n,C] at bound
    linarith only [bound,h.last_bound low,pos,lo,mul_le_mul_of_nonneg_right lo pos.le]
  exact (mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans enough

end Erdos917.Accounts
