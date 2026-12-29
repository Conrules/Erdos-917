import Erdos917.DrawColumns
import Erdos917.DrawMenu

/-!
# Counting the degree and overlap of the sampled conflict sets
-/

namespace Erdos917.Draw
open Finset SimpleGraph
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I] {N : V → Finset V}
  {R : V → V → Finset V} {k : ℝ}


noncomputable def tests (N : V → Finset V) (R : V → V → Finset V)
    (f : I → V) (x : V) (i : I) := (core N f).filter (fun z => f i ∈ R x z)

theorem costs_eq (N : V → Finset V) (R : V → V → Finset V) (D : Finset I)
    (f : I → V) :
    costs N R D f = ∑ x ∈ core N f, (((core N f).filter fun z => ∀ i ∈ D,
      f i ∈ R x z).card:ℝ) := by
  have h : univ.filter (fun z => Meets N R D z f) =
      ((core N f) ×ˢ (core N f)).filter (fun z => ∀ i ∈ D, f i ∈ R z.1 z.2) := by
    ext
    rw [mem_filter,mem_filter,mem_product,and_assoc]
    exact (and_iff_right (mem_univ _))
  rw [costs,sum_boole,h,← sum_boole,sum_product]
  exact sum_congr rfl fun _ _ => sum_boole _ _

theorem degree_sum (N : V → Finset V) (R : V → V → Finset V) (f : I → V) :
    ∑ x ∈ core N f, degree (tests N R f x) = ∑ i, costs N R {i} f := by
  unfold degree
  rw [sum_comm]
  simp [costs_eq,tests]

theorem overlap_sum (N : V → Finset V) (R : V → V → Finset V) (f : I → V) :
    ∑ x ∈ core N f, repeatCost (tests N R f x) =
      ∑ i, ∑ j, if i = j then 0 else costs N R {i,j} f := by
  unfold repeatCost
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : i = j
  · simp [e]
  simp only [if_neg e,costs_eq]
  refine sum_congr rfl fun x _ => ?_
  have h : tests N R f x i ∩ tests N R f x j =
      (core N f).filter (fun z => ∀ u ∈ ({i,j} : Finset I), f u ∈ R x z) := by
    ext
    simp [tests]
    tauto
  rw [h]

theorem degree_estimate (I : Type*) [Fintype I] (N : V → Finset V)
    (size : ∀ x z, ((R x z).card:ℝ) ≤ k) :
    ∑ f : I → V, ∑ x ∈ core N f, degree (tests N R f x) ≤
      Fintype.card I * (k * ∑ z, co N z^(Fintype.card I-1)) := by
  simp_rw [degree_sum]
  rw [sum_comm]
  have h := sum_le_sum (s := univ) fun i _ => estimate N size ({i} : Finset I)
  simpa only [card_singleton,pow_one,sum_const,nsmul_eq_mul,card_univ] using h

theorem repeat_estimate (I : Type*) [Fintype I] (N : V → Finset V)
    (size : ∀ x z, ((R x z).card:ℝ) ≤ k) :
    ∑ f : I → V, ∑ x ∈ core N f, repeatCost (tests N R f x) ≤
      (Fintype.card I:ℝ)^2 * (k^2 * ∑ z, co N z^(Fintype.card I-2)) := by
  have one (i j : I) :
      (∑ f, if i = j then 0 else costs N R {i,j} f) ≤
        k^2 * ∑ z, co N z^(Fintype.card I-2) := by
    by_cases h : i = j
    · simp only [if_pos h,sum_const_zero]
      exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) _)
    simpa [h] using estimate N size ({i,j} : Finset I)
  simp_rw [overlap_sum]
  rw [sum_comm]
  have h := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => one i j
  rw [sq (Fintype.card I:ℝ),mul_assoc]
  simp only [sum_const,nsmul_eq_mul,card_univ] at h
  apply le_trans _ h
  exact le_of_eq (sum_congr rfl fun _ _ => sum_comm)

end Erdos917.Draw
