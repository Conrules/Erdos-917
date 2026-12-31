import Erdos917.ProfileExpense

/-!
# Total cost of the first witness list
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d α μ : ℕ} {q θ β δ E τ η : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}

theorem affordable_full
    (low : vacancies G B C + 2*r*((B.card:ℝ)+C.card) ≤ (A.card:ℝ)^2*q)
    (cap : τ ≤ A.card*θ) (far : q+θ ≤ 1) : Affordable G A B C q θ r τ := by
  refine ⟨cap,.inr (low.trans (le_add_of_nonneg_right ?_))⟩
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [far])) (sub_nonneg.mpr cap)

theorem Tested.fund_le (t : Tested G A B C O R q θ r d)
    (ok : Affordable G A B C q θ r α) :
    (fund G A O α:ℝ) ≤ (∑ p ∈ O, expense G A B C q p) + (O \ R).card*(α:ℝ) := by
  have each (p : V) (_ : p ∈ O) :
      (contact G A α p:ℝ) ≤ expense G A B C q p + if p ∉ R then (α:ℝ) else 0 := by
    by_cases hp : p ∈ R
    · rw [if_neg (not_not.mpr hp),add_zero]
      exact t.payment hp ok
    · rw [if_pos hp]
      exact (Nat.cast_le.mpr (contact_le G A α p)).trans
        (le_add_of_nonneg_left (expense_nonneg G A B C q p))
  have loss : (O.filter fun p => p ∉ R) = O \ R := by
    ext p
    simp
  have upper := sum_le_sum each
  rw [sum_add_distrib,← sum_filter,loss,sum_const,nsmul_eq_mul] at upper
  have eq : fund G A O α = ∑ p ∈ O, contact G A α p := sum_finset_coe (contact G A α) O
  rw [eq,Nat.cast_sum]
  exact upper

theorem Tested.fund_full (t : Tested G A B C O R q θ r d)
    (low : vacancies G B C + 2*r*((B.card:ℝ)+C.card) ≤ (A.card:ℝ)^2*q)
    (cap : (α:ℝ) ≤ A.card*θ) :
    (fund G A O α:ℝ) ≤ (∑ p ∈ O, expense G A B C q p) + (O \ R).card*(α:ℝ) :=
  t.fund_le (affordable_full low cap t.parts.far)

end Erdos917.Profile
