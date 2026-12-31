import Erdos917.BiasLikelihood

/-!
# Controlling two truncated products by the probability of a shared mark
-/

namespace Erdos917.Bias
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

open Draw

variable {V : Type*} [Fintype V] {w : V → ℝ} {d : Rates} {x : V} {S T : Finset V}

omit [Fintype V] in
theorem Light.disjoint_case (h : Light d w) {f : V → Bool} (none : Miss (S ∩ T) f) :
    density d w S f*density d w T f ≤ density d w (S ∪ T) f := by
  have e : density d w (S ∩ T) f ≤ 1 := by
    apply prod_le_one (fun x _ => h.ratio_nn x (f x))
    intro x hx
    rw [none x hx]
    exact (h.ratio_zero x).2
  have eq : density d w S f*density d w T f =
      density d w (S ∪ T) f*density d w (S ∩ T) f := by
    unfold density
    rw [prod_union_inter]
  rw [eq]
  exact mul_le_of_le_one_right (h.density_nn _ _) e

omit [Fintype V] in
theorem Light.two_products (h : Light d w) (S T : Finset V) (f : V → Bool) :
    capped d w S f*capped d w T f ≤ density d w (S ∪ T) f+
      ceiling d*(density d w S f*(1-skip (S ∩ T) f)) := by
  by_cases e : Miss (S ∩ T) f
  · rw [skip,if_pos e,sub_self,mul_zero,mul_zero,add_zero]
    exact (mul_le_mul (min_le_right _ _) (min_le_right _ _) (h.capped_nn T f)
      (h.density_nn S f)).trans (h.disjoint_case e)
  rw [skip,if_neg e,sub_zero,mul_one,mul_comm (ceiling d)]
  exact le_add_of_nonneg_of_le (h.density_nn _ _) (mul_le_mul (min_le_right _ _)
    (min_le_left _ _) (h.capped_nn T f) (h.density_nn S f))

omit [Fintype V] in
theorem shifted_in (d : Rates) (w : V → ℝ) (sub : T ⊆ S) :
    (∑ x ∈ T, shifted d w S x) = d.t*∑ x ∈ T, w x := by
  rw [mul_sum]
  exact sum_congr rfl fun x hx => if_pos (sub hx)

theorem Light.second (h : Light d w) (S T : Finset V) :
    avg (prior d w) (fun f => capped d w S f*capped d w T f) ≤
      1+budget d*∑ x ∈ S ∩ T, w x := by
  have a := h.legal.mono (h.two_products S T)
  rw [avg_add,h.unit,avg_smul,h.change,avg_sub,avg_const,no_mark] at a
  have u := (h.valid S).loss (S ∩ T)
  rw [shifted_in d w inter_subset_left] at u
  refine a.trans (add_le_add le_rfl ?_)
  apply (mul_le_mul_of_nonneg_left u (ceiling_pos d).le).trans
  rw [← mul_assoc,mul_comm (ceiling d)]
  exact mul_le_mul_of_nonneg_right (room d) (sum_nonneg fun x _ => h.non x)

end

end Erdos917.Bias
