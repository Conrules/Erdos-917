import Erdos917.ColumnRowCollect

/-!
# A unit coefficient for the sum of the witness dimensions in the limit
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} {N A M W : Y → Finset X} {U : Finset X}
  {P : I → Finset X} {Q : Finset Y} {D : J → Finset Y}
  {i : I} {j : J} {y : Y} {x : X} {L : X → Prop} {R : Y → Prop}
  {h k m n : ℕ}
  [Fintype X] [Fintype Y]
  {F : Type*} [AddCommGroup F] [Module ℚ F] [FiniteDimensional ℚ F]
  {b : Y → X → F} {Z : J → Y → X → F}
  [Fintype J]

theorem pure_row_count (sub : ∀ y, M y ⊆ N y)
    (cert : ∀ y, ∀ x ∈ M y, ∃ j, y ∈ D j ∧
      (h+1 ≤ (rowAt (D j) N x).card →
        Isolate (D j) N (fun _ _ => (0 : ℚ)) (Z j) y x)) :
    h*(∑ y, (M y).card) ≤
      h*(∑ x, (sparseAt D N h x).card) + (h+1)*(∑ j, finrank ℚ (errorSpace (Z j))) := by
  let T : J → Y → Finset X := fun j y => (M y).filter fun x =>
    h+1 ≤ (rowAt (D j) N x).card ∧ Isolate (D j) N (fun _ _ => (0 : ℚ)) (Z j) y x
  have bound : (∑ y, (M y).card) ≤ (∑ x, (sparseAt D N h x).card) +
      ∑ j, ∑ y ∈ D j, (T j y).card := by
    apply row_collect sub T
    intro y x hx
    obtain ⟨j,hy,test⟩ := cert y x hx
    exact ⟨j,hy,fun l => mem_filter.mpr ⟨hx,l,test l⟩⟩
  refine (Nat.mul_le_mul_left h bound).trans ?_
  rw [Nat.mul_add]
  apply Nat.add_le_add_left
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun j _ => pure_row_rank
    (fun y _ x hx => sub y (mem_filter.mp hx).1)
    (fun _ _ _ hx => (mem_filter.mp hx).2.1) (fun _ _ _ hx => (mem_filter.mp hx).2.2)

omit [Fintype J] in
theorem short_rows_cost (N : Y → Finset X)
    (p : PrivateBound (fun j => (D j : Set Y)) m) (h : ℕ) :
    (∑ x, (sparseAt D N h x).card) ≤ Fintype.card X * (2*(h+1)*m) := by
  have b := sum_le_sum (s := univ) fun x _ => p.short_card (rowAt univ N x) (h+1)
  simpa only [sparseAt,sum_const,card_univ,smul_eq_mul] using b

end Erdos917.ColumnElim
