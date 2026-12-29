import Erdos917.CubeSigned
import Erdos917.TravelBudget
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Estimating a whole sequence of signed displacements with one functional
-/

namespace Erdos917.TraceFit.Travel
open Finset SimpleGraph
open scoped Classical

open Cube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Type*} [Fintype D] {L t : ℕ} {h : ℝ}


noncomputable def cost (g : D → E) (φ : StrongDual ℝ E) (L : ℕ) (h : ℝ) :=
  2*((L:ℝ)*h + ∑ i, max (|φ (g i)|-h) 0)

theorem linear_step (g : D → E) (φ : StrongDual ℝ E) {a b : D → ℚ}
    (hp : 0 ≤ h) (u : Signs a) (v : Signs b)
    (w : Cube.dist (fun i => -a i) b ≤ L) :
    φ (signed g a + signed g b) ≤ cost g φ L h := by
  rw [signed_add g u v,map_smul,smul_eq_mul,map_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  let S := diff (fun i => -a i) b
  have hw : (S.card:ℝ) ≤ L := Nat.cast_le.mpr w
  calc
    _ ≤ ∑ i ∈ S, (h + max (|φ (g i)|-h) 0) := by
      apply sum_le_sum
      intro i _
      have m := le_max_left (|φ (g i)|-h) 0
      rcases u i with e|e
      · simp only [e,Rat.cast_one,one_smul]
        linarith only [m,le_abs_self (φ (g i))]
      simp only [e,Rat.cast_neg,Rat.cast_one,neg_smul,one_smul,map_neg]
      linarith only [m,neg_le_abs (φ (g i))]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hw hp)
        (sum_le_sum_of_subset_of_nonneg (subset_univ S)
          (fun _ _ _ => le_max_right _ _))

theorem charge_power (x : ℝ) (hp : 0 < h) (n : ℕ) :
    max (|x|-h) 0 * h^n ≤ |x|^(n+1) := by
  rcases le_total |x| h with l|l
  · rw [max_eq_right (sub_nonpos.mpr l),zero_mul]
    positivity
  rw [max_eq_left (sub_nonneg.mpr l),pow_succ']
  exact mul_le_mul (sub_le_self _ hp.le) (pow_le_pow_left₀ hp.le l _)
    (by positivity) (abs_nonneg _)

end Erdos917.TraceFit.Travel
