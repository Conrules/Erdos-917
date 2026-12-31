import Erdos917.ProfileKnots

/-!
# Transporting the integer tests to the real line
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

variable {d k g D a b : ℕ} {L : List Ray} {l x r : ℝ}

theorem real_trunc (u v : ℕ) : ((u-v:ℕ):ℝ) = max ((u:ℝ)-v) 0 := by
  rcases le_total v u with h|h
  · rw [Nat.cast_sub h,max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_right (sub_nonpos.mpr (by exact_mod_cast h))]

theorem price_trunc (A B a b : ℕ) (pos : 0 < (b:ℝ)) :
    ((A*b-B*a:ℕ):ℝ) = (b:ℝ)*max ((A:ℝ)-B*(a/b:ℝ)) 0 := by
  rw [real_trunc, mul_max_of_nonneg _ _ pos.le,mul_zero]
  push_cast
  congr 1
  field_simp

theorem Ray.eval_real (f : Ray) (d k a b : ℕ) (pos : 0 < (b:ℝ)) :
    (f.eval d k a b:ℝ) = (b:ℝ)^2*f.value d k (a/b) := by
  have test : ((d:ℝ) < k*((a:ℝ)/b)) ↔ d*b < k*a := by
    rw [← mul_div_assoc,lt_div_iff₀ pos]
    exact_mod_cast Iff.rfl
  unfold Ray.eval Ray.value
  dsimp only
  simp only [test]
  by_cases lt : d*b < k*a
  · simp only [if_pos lt,Nat.cast_add,Nat.cast_mul,price_trunc _ _ _ _ pos]
    field_simp
  · simp only [if_neg lt,add_zero,Nat.cast_mul,Nat.cast_add,price_trunc _ _ _ _ pos]
    field_simp

theorem whole_real (d k a b : ℕ) (L : List Ray) (pos : 0 < (b:ℝ)) :
    (whole d k a b L:ℝ) = (b:ℝ)^2*total d k L (a/b) := by
  induction L with
  | nil => simp [whole,total]
  | cons f L ih => rw [whole,Nat.cast_add,f.eval_real d k a b pos,ih,total,mul_add]

theorem accept_bound (pos : 0 < b) (h : accept g D d k L (a,b)) :
    (D:ℝ) ≤ g*((a:ℝ)/b)+total d k L (a/b) := by
  have bp : 0 < (b:ℝ) := by exact_mod_cast pos
  have ht : D*b^2 ≤ g*a*b + whole d k a b L := of_decide_eq_true h
  have ht' : (D:ℝ)*b^2 ≤ g*(a:ℝ)*b + whole d k a b L := by exact_mod_cast ht
  rw [whole_real _ _ _ _ _ bp] at ht'
  apply le_of_mul_le_mul_left _ (pow_pos bp 2)
  rw [mul_add,show (b:ℝ)^2*(g*((a:ℝ)/b)) = (g:ℝ)*a*b by field_simp]
  exact (mul_comm _ _).le.trans ht'

end Erdos917.Profile
