import Erdos917.ColumnFragments

/-!
# Keeping the actual number of exceptional positions on both shores
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} {N A M W : Y → Finset X} {U : Finset X}
  {P : I → Finset X} {Q : Finset Y} {D : J → Finset Y}
  {i : I} {j : J} {y : Y} {x : X} {L : X → Prop} {R : Y → Prop}
  {h k m n : ℕ}
  [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

variable {C : Type*} [Fintype C] {label : J → I → Y → C}

theorem palette_exact
    (cert : ∀ y, ∀ x ∈ M y, ∃ i j L R, Cut N (P i) (D j) y x L R ∧
      (h+1 ≤ (rowAt (D j) N x).card → ConstantOnColors N (P i) (D j) (label j i) R))
    :
    h*(∑ y, (M y).card) ≤ h*(∑ x, (sparseAt D N h x).card) +
      (h+1)*(∑ j, ∑ i, ((activeColors N (P i) (D j) (label j i)).card-1)) := by
  refine le_trans (active_rank (D := D) (h := h) (P := P) (N := N)
    (E := fun j => palette N P (D j) (label j))
    (V := fun j => paletteBasis (label j)) ?_) ?_
  · intro y x hx
    obtain ⟨i,j,L,R,cut,ok⟩ := cert y x hx
    exact ⟨i,j,L,R,cut,fun high => (ok high).active⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (sum_le_sum fun j _ =>
    (link_rank P (paletteBasis (label j)) (palette N P (D j) (label j))).trans
      (palette_size N P (D j) (label j)))) _

theorem fragment_exact (sub : ∀ y, A y ⊆ M y)
    (cert : ∀ y, ∀ x ∈ M y, ∃ i j L R, Cut N (P i) (D j) y x L R)
    (h : ℕ) :
    h*(∑ y, (M y).card) ≤
      h*((∑ y, ((M y) \ A y).card) + (∑ x, (sparseAt D A h x).card)) +
        (h+1)*(∑ j, ∑ i, fragments N A (P i) (D j)) := by
  have subN (y : Y) : A y ⊆ N y := by
    intro x hx
    obtain ⟨_,_,_,_,c⟩ := cert y x (sub y hx)
    exact c.edge
  let label (j : J) (i : I) := cutClass N (P i) (D j)
  have b : h*(∑ y, (A y).card) ≤ h*((∑ x, (sparseAt D A h x).card)) +
      (h+1)*(∑ j, ∑ i, fragments N A (P i) (D j)) := by
    apply palette_exact (label := label) (P := P) (N := A)
    intro y x hx
    obtain ⟨i,j,L,R,c⟩ := cert y x (sub y hx)
    exact ⟨i,j,L,R,c.shrink subN hx,fun _ => c.class_constant A⟩
  have split : (∑ y, (M y).card) =
      (∑ y, ((M y) \ A y).card) + ∑ y, (A y).card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun y _ => (card_sdiff_add_card_eq_card (sub y)).symm
  rw [split,Nat.mul_add,Nat.mul_add h _ (∑ x, (sparseAt D A h x).card),add_assoc]
  exact Nat.add_le_add_left b _

end Erdos917.ColumnElim
