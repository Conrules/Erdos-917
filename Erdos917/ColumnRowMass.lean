import Erdos917.ColumnAligned

/-!
# Rows occurring at many columns of one witness
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} {N A M W : Y → Finset X} {U : Finset X}
  {P : I → Finset X} {Q : Finset Y} {D : J → Finset Y}
  {i : I} {j : J} {y : Y} {x : X} {L : X → Prop} {R : Y → Prop}
  {h k m n : ℕ}

noncomputable def rowAt (Q : Finset Y) (N : Y → Finset X) (x : X) :=
  Q.filter fun y => x ∈ N y

theorem rowAt_mem : y ∈ rowAt Q N x ↔ y ∈ Q ∧ x ∈ N y := mem_filter

theorem rowAt_mono (sub : ∀ y ∈ Q, A y ⊆ N y) (x : X) :
    rowAt Q A x ⊆ rowAt Q N x := by
  intro y hy
  obtain ⟨a,b⟩ := rowAt_mem.mp hy
  exact rowAt_mem.mpr ⟨a,sub y a b⟩

variable [Fintype X]

theorem rowAt_sum (Q : Finset Y) (A : Y → Finset X) :
    (∑ x, (rowAt Q A x).card) = ∑ y ∈ Q, (A y).card := by
  calc
    _ = ∑ x, ∑ y ∈ Q, if x ∈ A y then 1 else 0 := by
      simp only [rowAt,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
    _ = ∑ y ∈ Q, ∑ x, if x ∈ A y then 1 else 0 := sum_comm
    _ = _ := by simp

noncomputable def paidRows (Q : Finset Y) (A : Y → Finset X) (h : ℕ) :=
  univ.filter fun x => h ≤ (rowAt Q A x).card

theorem paidRows_cost (Q : Finset Y) (A : Y → Finset X) (h : ℕ) :
    h*(paidRows Q A h).card ≤ ∑ y ∈ Q, (A y).card := by
  rw [←rowAt_sum]
  calc
    _ = ∑ _x ∈ paidRows Q A h, h := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ x ∈ paidRows Q A h, (rowAt Q A x).card :=
      sum_le_sum fun _ hx => (mem_filter.mp hx).2
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

theorem rowAt_extra (high : h ≤ (rowAt Q N x).card) (off : x ∉ paidRows Q A h) :
    ∃ y ∈ Q, x ∈ N y ∧ x ∉ A y := by
  by_contra! no
  have sub : rowAt Q N x ⊆ rowAt Q A x := by
    intro y hy
    obtain ⟨a,b⟩ := rowAt_mem.mp hy
    exact rowAt_mem.mpr ⟨a,no y a b⟩
  exact off (mem_filter.mpr ⟨mem_univ _,high.trans (card_le_card sub)⟩)

end Erdos917.ColumnElim
