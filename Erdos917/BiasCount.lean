import Erdos917.BiasLikelihood

/-!
# A first moment estimate for truncating the likelihood ratio
-/

namespace Erdos917.Bias
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

open Real

variable {V : Type*} [Fintype V] {w : V → ℝ} {d : Rates} {x : V} {S T : Finset V}

def marks (S : Finset V) (f : V → Bool) : ℝ := ∑ x ∈ S, keep x f

omit [Fintype V] in
theorem marks_nn (S : Finset V) (f : V → Bool) : 0 ≤ marks S f := by
  apply sum_nonneg
  intro x _
  unfold keep
  split <;> norm_num

omit [Fintype V] in
theorem Light.exp_bound (h : Light d w) (S : Finset V) (f : V → Bool) :
    density d w S f ≤ exp (5*d.b*marks S f) := by
  rw [marks,mul_sum,Real.exp_sum]
  refine prod_le_prod (fun x _ => h.ratio_nn x (f x)) fun x _ => ?_
  cases e : f x
  · simpa [keep,e] using (h.ratio_zero x).2
  simpa [keep,e,ratio] using bonus d

omit [Fintype V] in
theorem Light.truncate (h : Light d w) (S : Finset V) (f : V → Bool) :
    2*d.t^2*density d w S f ≤
      2*d.t^2*capped d w S f+density d w S f*marks S f := by
  rcases le_total (marks S f) (2*d.t^2) with e|e
  · have u := (h.exp_bound S f).trans (show exp (5*d.b*marks S f) ≤ ceiling d by
      rw [ceiling,exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left e d.length.le])
    rw [capped,min_eq_right u]
    exact le_add_of_nonneg_right (mul_nonneg (h.density_nn S f) (marks_nn S f))
  apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (h.capped_nn S f))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left e (h.density_nn S f)

theorem marks_mean (d : Rates) (w : V → ℝ) (S : Finset V) :
    avg (shifted d w S) (marks S) = d.t*∑ x ∈ S, w x := by
  unfold marks
  rw [avg_sum,mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [avg_keep,shifted,if_pos hx]

theorem Light.mean_ge (h : Light d w) (mass : ∑ x ∈ S, w x ≤ d.t) :
    1/2 ≤ avg (prior d w) (capped d w S) := by
  have a := h.legal.mono (h.truncate S)
  rw [avg_add,avg_smul,avg_smul,h.unit,h.change,marks_mean] at a
  have := d.pos
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*d.t^2)
  linarith only [a,mul_le_mul_of_nonneg_left mass d.pos.le]

end

end Erdos917.Bias
