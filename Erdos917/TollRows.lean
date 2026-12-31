import Erdos917.TollSlots

/-!
# Charging the repeated choices and short rows
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} {P : I → Finset X} {Q : J → Finset Y}
  {N M : Y → Finset X} {k H t m n l h B H₁ : ℕ} {r : X → ℕ} {u : Y → ℕ} {v w : Y → X → ℕ} {z : J → ℕ}
  [Fintype X]

theorem paid_row (lim : ∀ y x, w y x ≤ H₁)
    (cert : ∀ y, ∀ x ∈ M y, ∃ i j L Z, v y x ≤ z j ∧ Cut N (P i) (Q j) y x L Z)
    (p : PrivateBound (fun i => (P i : Set X)) n)
    (R : ∀ i, Slots (P i) r H k) (ht : t < H) (y : Y) :
    (k-1) * (∑ x ∈ M y ∩ window r t, w y x) ≤ (k-1) * (2*k*n) * H₁ +
      ∑ s, ∑ x ∈ paid v z Q N M R t s y, w y x := by
  let S := M y ∩ window r t
  let D := short (fun i => (P i : Set X)) (window r t) k
  let F := fun s => paid v z Q N M R t s y
  have one (x : X) (hx : x ∈ S) :
      (k-1) * w y x ≤ (if x ∈ D then (k-1)*H₁ else 0) +
        ∑ s, if x ∈ F s then w y x else 0 := by
    by_cases b : x ∈ D
    · rw [if_pos b]
      exact le_add_right (Nat.mul_le_mul_left _ (lim y x))
    · rw [if_neg b, Nat.zero_add, ← sum_filter, sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (paid_many cert R ht (y := y) (mem_sdiff.mpr ⟨hx,b⟩))
  have a := sum_le_sum one
  rw [← Finset.mul_sum, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, sum_comm] at a
  apply a.trans
  apply Nat.add_le_add
  · rw [← Nat.mul_assoc, Nat.mul_comm _ (k-1)]
    have small : (S.filter fun x => x ∈ D).card ≤ 2*k*n :=
      (card_le_card (show S.filter (fun x => x ∈ D) ⊆ D from
        fun _ hx => (mem_filter.mp hx).2)).trans (p.short_card _ _)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small)
  · apply sum_le_sum
    intro s _
    rw [← sum_filter]
    apply sum_le_sum_of_subset
    exact fun _ hx => (mem_filter.mp hx).2

theorem weighted_windows (lim : ∀ x, r x ≤ H) (M : Finset X) (f : X → ℕ) :
    (∑ t ∈ range H, ∑ x ∈ M ∩ window r t, f x) = ∑ x ∈ M, r x * f x := by
  have e (t : ℕ) : (∑ x ∈ M ∩ window r t, f x) =
      ∑ x ∈ M, (if x ∈ window r t then 1 else 0) * f x := by
    simp only [ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter]
  simp only [e]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by rw [← Finset.sum_mul, times_in (lim x)]


end Erdos917.ColumnElim
