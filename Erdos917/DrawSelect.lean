import Erdos917.DrawVariance

/-!
# Charging unsatisfied selections to degree and overlap
-/

namespace Erdos917.Draw
open Finset SimpleGraph
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I] {x : V} {p C : ℝ} {W : Finset V}


noncomputable def win (p : ℝ) (x : V) (A : I → Finset V) : ℝ :=
  ∑ f, if ∃ i, Miss (A i) f then atPoint p x f else 0

noncomputable def chosen (W : Finset V) (A : V → I → Finset V) (f : V → Bool) : Finset V :=
  W.filter fun v => f v = true ∧ ∃ i, Miss (A v i) f

theorem wins_le (a : 0 ≤ p) (b : p ≤ 1) (A : V → I → Finset V)
    {m : ℝ} (small : ∀ f, ((chosen W A f).card:ℝ) ≤ m) :
    ∑ x ∈ W, win p x (A x) ≤ m := by
  have one (f : V → Bool) (_ : f ∈ univ) :
      (∑ x ∈ W, if ∃ i, Miss (A x i) f then atPoint p x f else 0) ≤ mass p f * m := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (small f) (nonneg a b f))
    unfold chosen
    rw [← sum_boole,mul_sum]
    refine sum_le_sum fun x _ => ?_
    unfold atPoint
    by_cases h : ∃ i, Miss (A x i) f <;> simp [h]
  unfold win
  rw [sum_comm]
  have h := sum_le_sum one
  rw [← sum_mul,total,one_mul] at h
  exact h

theorem single (a : 0 ≤ p) (b : p ≤ 1/2) (c : 0 < C) (A : I → Finset V)
    (outside : ∀ i, x ∉ A i) :
    p*(Fintype.card I:ℝ)^2 ≤ win p x A * (Fintype.card I:ℝ)^2 +
      p * (2*(Fintype.card I:ℝ)*(p/C)) * degree A +
      Real.exp (4*C) * (p * Fintype.card I + p^2 * repeatCost A) := by
  let t := (Fintype.card I:ℝ)
  have one (f : V → Bool) (_ : f ∈ univ) :
      atPoint p x f * t^2 ≤
        (if ∃ i, Miss (A i) f then atPoint p x f else 0) * t^2 +
        atPoint p x f * (2*t*(p/C)*degree A) +
        Real.exp (4*C) * (atPoint p x f * drift p A f ^ 2) := by
    have h : 0 ≤ atPoint p x f := by
      unfold atPoint
      split
      · exact nonneg a (by linarith) _
      exact le_rfl
    by_cases good : ∃ i, Miss (A i) f
    · rw [if_pos good]
      have d : 0 ≤ degree A := sum_nonneg fun _ _ => Nat.cast_nonneg _
      have : 0 ≤ atPoint p x f * (2*t*(p/C)*degree A) := by positivity
      exact le_trans (le_add_of_nonneg_right this) (le_add_of_nonneg_right (by positivity))
    rw [if_neg good]
    have h' := mul_le_mul_of_nonneg_left (no_skip a b c A f good) h
    unfold t
    linarith only [h']
  have all := sum_le_sum one
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,← sum_mul,retained,← mul_sum] at all
  rw [mul_assoc p (2*(Fintype.card I:ℝ)*(p/C))]
  exact all.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (variance a (by linarith) A outside) (Real.exp_pos _).le))

end Erdos917.Draw
