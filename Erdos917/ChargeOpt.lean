import Erdos917.ChargeState
import Erdos917.ChargeProbe

/-!
# Weighted degrees at a maximum of the potential
-/

namespace Erdos917.Charge
open Finset SimpleGraph
open scoped Classical

noncomputable section

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {i : I}
    {X Y U : Finset V} {x y z : V} {w g : V → ℝ} {a q τ : ℝ}

theorem Best.row (h : Best F d a U w) (x : V) :
    w x*(∑ y, F.unitCost d x y * w y) ≤ utility a d.b (w x) := by
  let g (v : V) : ℝ := if v = x then 0 else w v
  have lo (v) : 0 ≤ g v := by unfold g; split; exact le_rfl; exact h.non v
  have up (v) : g v ≤ w v := by unfold g; split; exact h.non v; exact le_rfl
  have state : State F U g :=
    ⟨h.free,lo,fun v => (up v).trans (h.small v),fun v e => h.room v (e.trans_le (up v))⟩
  have delta : (∑ v, utility a d.b (g v)) + utility a d.b (w x) =
      ∑ v, utility a d.b (w v) := by
    have eq (v) : utility a d.b (g v)+(if v = x then utility a d.b (w v) else 0) =
        utility a d.b (w v) := by by_cases e : v = x <;> simp [g,e,utility_zero]
    simpa only [sum_add_distrib,sum_ite_eq',mem_univ,if_true] using
      sum_congr (s₁ := univ) rfl (fun v _ => eq v)
  have save : F.penalty d g + w x*(∑ y, F.unitCost d x y * w y) ≤ F.penalty d w := by
    let r (v) := w v*(∑ y, F.unitCost d v y * w y)
    have step (v) : (∑ y, F.unitCost d v y * (g v*g y)) + (if v = x then r v else 0) ≤
        ∑ y, F.unitCost d v y * (w v*w y) := by
      by_cases vx : v = x
      · rw [if_pos vx,show g v = 0 by simp [g,vx]]
        simp only [zero_mul,mul_zero,sum_const_zero,zero_add,r,mul_sum]
        exact sum_le_sum fun y _ => le_of_eq (by ring)
      rw [if_neg vx,add_zero]
      exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
        (mul_le_mul (up v) (up y) (lo y) (h.non v)) (cost_range _ _ _ _).1
    simpa only [Network.penalty,sum_add_distrib,sum_ite_eq',mem_univ,if_true,r] using
      sum_le_sum (s:=univ) (fun v _ => step v)
  have main := h.top U g state
  unfold Network.score at main
  linarith only [main,save,delta]

theorem Best.price (h : Best F d a U w) (ha : 0 < a) (hx : 0 < w x) :
    ∑ y, F.unitCost d x y * w y ≤ 1 :=
  le_of_mul_le_mul_left
    (((h.row x).trans (utility_upper ha d.length hx.le)).trans (mul_one _).symm.le) hx

theorem Best.bound (h : Best F d a U w) (ha : 0 < a) (x : V) :
    w x ≤ a*Real.exp d.b := by
  rcases (h.non x).eq_or_lt with eq|hx
  · rw [← eq]; positivity
  exact utility_cap ha d.length hx ((mul_nonneg hx.le (sum_nonneg fun y _ =>
    mul_nonneg (cost_range _ _ _ _).1 (h.non y))).trans (h.row x))

theorem Best.bounded (h : Best F d a U w) (ha : 0 < a) (cap : d.K*(a*Real.exp d.b) ≤ 1) :
    Bounded d w :=
  ⟨h.non,fun x => (mul_le_mul_of_nonneg_left (h.bound ha x) d.top.le).trans cap⟩

theorem Best.own (h : Best F d a U w) (ha : 0 < a) (hx : 0 < w x) :
    ∑ y ∈ F.inside x, w y ≤ 1 := by
  apply le_trans _ (h.price ha hx)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (F.inside x))
    (fun v _ _ => mul_nonneg (cost_range _ _ _ _).1 (h.non v)))
  apply sum_le_sum
  intro y hy
  obtain ⟨xy,e⟩ := in_inside.mp hy
  simp [Network.unitCost,xy,e]

theorem Best.other (h : Best F d a U w) (ha : 0 < a) (hx : 0 < w x) :
    ∑ y ∈ F.far x, w y ≤ d.t := by
  apply le_of_mul_le_mul_left _ (one_div_pos.mpr d.pos)
  rw [one_div_mul_cancel d.pos.ne',mul_sum]
  apply le_trans _ (h.price ha hx)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (F.far x))
    (fun v _ _ => mul_nonneg (cost_range _ _ _ _).1 (h.non v)))
  apply sum_le_sum
  intro y hy
  obtain ⟨e,xy⟩ := near_mem.mp hy
  simp [Network.unitCost,xy,Ne.symm (in_away.mp e)]

end

end Erdos917.Charge
