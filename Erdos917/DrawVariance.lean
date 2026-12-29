import Erdos917.DrawPair

/-!
# The variance cost of a vertex with many ways to be selected
-/

namespace Erdos917.Draw
open Finset SimpleGraph
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I] {x : V} {p C : ℝ} {W : Finset V}


noncomputable def degree (A : I → Finset V) : ℝ := ∑ i, ((A i).card:ℝ)

noncomputable def repeatCost (A : I → Finset V) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else ((A i ∩ A j).card:ℝ)

noncomputable def drift (p : ℝ) (A : I → Finset V) (f : V → Bool) : ℝ :=
  ∑ i, diff p (A i) f

omit [Fintype I] in
theorem pair_bound (a : 0 ≤ p) (b : p ≤ 1) (A : I → Finset V)
    (outside : ∀ i, x ∉ A i) (i j : I) :
    (∑ f, atPoint p x f * (diff p (A i) f * diff p (A j) f)) ≤
      (if i = j then p else 0) + p^2 * (if i = j then 0 else ((A i ∩ A j).card:ℝ)) := by
  rw [covariance p (outside i) (outside j)]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl,if_pos rfl,mul_zero,add_zero,union_idempotent]
    apply mul_le_of_le_one_right a
    nlinarith [missing_le a b (A i)]
  rw [if_neg h,if_neg h,zero_add]
  linarith only [mul_le_mul_of_nonneg_left (joint a b (A i) (A j)) a]

theorem variance (a : 0 ≤ p) (b : p ≤ 1) (A : I → Finset V)
    (outside : ∀ i, x ∉ A i) :
    (∑ f, atPoint p x f * drift p A f ^ 2) ≤
      p * Fintype.card I + p^2 * repeatCost A := by
  have h := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => pair_bound a b A outside i j
  simp only [sum_add_distrib,← mul_sum,Fintype.sum_ite_eq,sum_const,card_univ,nsmul_eq_mul] at h
  rw [mul_comm p]
  unfold repeatCost
  apply le_trans _ h
  simp only [drift,sq,sum_mul_sum]
  simp only [mul_sum]
  exact le_of_eq (by rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm)

omit [Fintype V] in
theorem no_skip (a : 0 ≤ p) (b : p ≤ 1/2) (c : 0 < C)
    (A : I → Finset V) (f : V → Bool) (fail : ¬ ∃ i, Miss (A i) f) :
    (Fintype.card I:ℝ)^2 ≤ 2*(Fintype.card I:ℝ)*(p/C)*degree A +
      Real.exp (4*C)*drift p A f ^ 2 := by
  have bound := sum_le_sum (s := univ) fun i _ => miss_lower a b c (A i)
  rw [sum_sub_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,mul_one,card_univ] at bound
  have eq : drift p A f = ∑ i, missing p (A i) := by
    refine sum_congr rfl fun i _ => ?_
    have h : ¬ Miss (A i) f := fun yes => fail ⟨i,yes⟩
    simp [diff,skip,h]
  rw [← eq] at bound
  have exp : Real.exp (4*C) = Real.exp (2*C)^2 := by
    rw [sq,← Real.exp_add]
    congr 1
    ring
  rw [exp]
  unfold degree
  linarith only [mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α:=ℝ) (Fintype.card I)),
    sq_nonneg ((Fintype.card I:ℝ) - Real.exp (2*C)*drift p A f)]

end Erdos917.Draw
