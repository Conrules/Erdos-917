import Erdos917.ProfileIncidence

/-!
# Weighted counts on a finite set of deletion targets
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

variable {ι V : Type*} {T : Finset ι} {a : ι → ℝ} {P Q R : ι → Prop} {b : ℝ}

/-- The weight carried by the targets satisfying a test. -/
noncomputable def votes (T : Finset ι) (a : ι → ℝ) (P : ι → Prop) : ℝ :=
  ∑ e ∈ T, if P e then a e else 0

theorem votes_nonneg (ha : ∀ e ∈ T, 0 ≤ a e) (P : ι → Prop) :
    0 ≤ votes T a P := by
  exact sum_nonneg fun e em => ite_nonneg (ha e em) le_rfl

theorem votes_mono (ha : ∀ e ∈ T, 0 ≤ a e)
    (imp : ∀ e ∈ T, P e → Q e) : votes T a P ≤ votes T a Q := by
  apply sum_le_sum
  intro e em
  by_cases h : P e
  · simp [h,imp e em h]
  · simpa [h] using (ite_nonneg (ha e em) (le_refl 0) :
        (0:ℝ) ≤ if Q e then a e else 0)

theorem votes_cover (ha : ∀ e ∈ T, 0 ≤ a e)
    (imp : ∀ e ∈ T, P e → Q e ∨ R e) : votes T a P ≤ votes T a Q + votes T a R := by
  unfold votes
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro e em
  have h := ha e em
  by_cases p : P e
  · rcases imp e em p with q|r
    · simp only [if_pos p,if_pos q,le_add_iff_nonneg_right]
      exact ite_nonneg h le_rfl
    · simp only [if_pos p,if_pos r,le_add_iff_nonneg_left]
      exact ite_nonneg h le_rfl
  · rw [if_neg p]
    exact add_nonneg (ite_nonneg h le_rfl) (ite_nonneg h le_rfl)

theorem votes_cap (ha : ∀ e ∈ T, a e ≤ b) (P : ι → Prop) :
    votes T a P ≤ ((T.filter P).card:ℝ)*b := by
  rw [votes,← sum_filter]
  exact (sum_le_card_nsmul _ _ _ (fun e m => ha e (mem_filter.mp m).1)).trans_eq
    (nsmul_eq_mul _ _)

theorem votes_fubini (T : Finset ι) (a : ι → ℝ) (U : Finset V) (p : V → ι → Prop) :
    (∑ v ∈ U, votes T a (p v)) =
    ∑ e ∈ T, ((U.filter fun v => p v e).card:ℝ)*a e := by
  unfold votes
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [← sum_filter,sum_const,nsmul_eq_mul]

theorem votes_rows (ha : ∀ e ∈ T, 0 ≤ a e) (row : ι → V)
    (unit : ∀ x, votes T a (fun e => row e = x) ≤ 1)
    (U : Finset V) : votes T a (fun e => row e ∈ U) ≤ U.card := by
  have h := sum_le_sum (s := U) (fun x _ => unit x)
  rw [votes_fubini T a U (fun x e => row e = x),sum_const,nsmul_eq_mul,mul_one] at h
  refine le_trans ?_ h
  apply sum_le_sum
  intro e em
  by_cases p : row e ∈ U
  · have one : U.filter (fun x => row e = x) = {row e} := by
      ext x
      simp [eq_comm]
      intro h
      rw [h]
      exact p
    rw [if_pos p,one,card_singleton,Nat.cast_one,one_mul]
  · rw [if_neg p]
    exact mul_nonneg (Nat.cast_nonneg _) (ha e em)

end Erdos917.Profile
