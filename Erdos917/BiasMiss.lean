import Erdos917.BiasPair
import Erdos917.BiasCount

/-!
# Avoiding the internal neighborhood after the change of measure
-/

namespace Erdos917.Bias
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

open Draw Real

variable {V : Type*} [Fintype V] {w : V → ℝ} {d : Rates} {x : V} {S T : Finset V}

def pay (d : Rates) (w : V → ℝ) (S T : Finset V) (f : V → Bool) : ℝ :=
  if Miss T f then capped d w S f else 0

theorem Light.discard (h : Light d w) (small : ∑ x ∈ T, w x ≤ 1) :
    avg (prior d w) (fun f => if Miss T f then 0 else 1) ≤ base d := by
  have e (f : V → Bool) : (if Miss T f then (0:ℝ) else 1) = 1-skip T f := by
    unfold skip
    split <;> norm_num
  simp_rw [e]
  rw [avg_sub,avg_const,no_mark]
  apply (h.legal.loss T).trans
  unfold prior
  rw [← mul_sum]
  exact mul_le_of_le_one_right (base_pos d).le small

theorem Light.pay_le (h : Light d w) (S T : Finset V) :
    avg (prior d w) (pay d w S T) ≤ 1 := by
  refine le_trans (h.legal.mono ?_) (h.mean_le S)
  intro f
  unfold pay
  split
  · exact le_rfl
  exact h.capped_nn _ _

omit [Fintype V] in
theorem stay_bound {p : V → ℝ} (h : Legal p) (S : Finset V) :
    stay p S ≤ exp (-(∑ x ∈ S, p x)) := by
  rw [← sum_neg_distrib,exp_sum]
  refine prod_le_prod (fun x _ => sub_nonneg.mpr (h x).2) fun x _ => ?_
  linarith only [Real.add_one_le_exp (-p x)]

theorem Light.suppression (h : Light d w) (S T : Finset V) :
    avg (prior d w) (pay d w S T) ≤ exp (-(d.t*∑ z ∈ S ∩ T, w z)) := by
  have hit (f : V → Bool) :
      pay d w S T f ≤ density d w S f*skip (S ∩ T) f := by
    by_cases none : Miss T f
    · have u : Miss (S ∩ T) f := fun x hx => none x (mem_inter.mp hx).2
      rw [pay,if_pos none,skip,if_pos u,mul_one]
      exact min_le_right _ _
    rw [pay,if_neg none]
    refine mul_nonneg (h.density_nn _ _) ?_
    unfold skip
    split <;> norm_num
  refine (h.legal.mono hit).trans ?_
  rw [h.change,no_mark]
  have u := stay_bound (h.valid S) (S ∩ T)
  rwa [shifted_in d w inter_subset_left] at u

theorem Light.common (h : Light d w) (S T : Finset V) :
    (∑ x ∈ S ∩ T, w x)*avg (prior d w) (pay d w S T) ≤ 1/d.t := by
  let c := ∑ x ∈ S ∩ T, w x
  have nn : 0 ≤ c := sum_nonneg fun x _ => h.non x
  have u := mul_le_mul_of_nonneg_left (h.suppression S T) nn
  refine u.trans ?_
  change c*exp (-(d.t*c)) ≤ _
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) d.pos]
  linarith only [add_one_le_exp (d.t*c)]

end

end Erdos917.Bias
