import Erdos917.ColumnPaletteCost
import Erdos917.ColumnCutClass

/-!
# Charging only additional cut classes that still meet the retained positions
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} {N A M W : Y → Finset X} {U : Finset X}
  {P : I → Finset X} {Q : Finset Y} {D : J → Finset Y}
  {i : I} {j : J} {y : Y} {x : X} {L : X → Prop} {R : Y → Prop}
  {h k m n : ℕ}
  [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

/-- Count the nonempty cut classes after restricting the positions queried.
All separations are still tested in the original rectangle. -/
noncomputable def fragments (N A : Y → Finset X) (U : Finset X) (Q : Finset Y) :=
  (activeColors A U Q (cutClass N U Q)).card - 1

theorem fragment_count (sub : ∀ y, A y ⊆ M y)
    (cert : ∀ y, ∀ x ∈ M y, ∃ i j L R, Cut N (P i) (D j) y x L R)
    (pr : PrivateBound (fun j => (D j : Set Y)) m) (h : ℕ) :
    h*(∑ y, (M y).card) ≤
      h*((∑ y, ((M y) \ A y).card) + Fintype.card X * (2*(h+1)*m)) +
        (h+1)*(∑ j, ∑ i, fragments N A (P i) (D j)) := by
  have subN (y : Y) : A y ⊆ N y := by
    intro x hx
    obtain ⟨_,_,_,_,c⟩ := cert y x (sub y hx)
    exact c.edge
  let label (j : J) (i : I) := cutClass N (P i) (D j)
  have b : h*(∑ y, (A y).card) ≤ h*(Fintype.card X * (2*(h+1)*m)) +
      (h+1)*(∑ j, ∑ i, fragments N A (P i) (D j)) := by
    apply palette_count (label := label) (P := P) (N := A) _ pr
    intro y x hx
    obtain ⟨i,j,L,R,c⟩ := cert y x (sub y hx)
    exact ⟨i,j,L,R,c.shrink subN hx,fun _ => c.class_constant A⟩
  have split : (∑ y, (M y).card) =
      (∑ y, ((M y) \ A y).card) + ∑ y, (A y).card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun y _ => (card_sdiff_add_card_eq_card (sub y)).symm
  rw [split,Nat.mul_add,Nat.mul_add h _ (Fintype.card X * _),add_assoc]
  exact Nat.add_le_add_left b _

noncomputable def thick (P : I → Finset X) (M : Y → Finset X) (k : ℕ) (y : Y) :=
  M y \ short (fun i => (P i : Set X)) (M y) k

omit [Fintype X] [Fintype Y] [Fintype I] [Fintype J] in
theorem thick_size (hx : x ∈ thick P M k y) (hi : x ∈ P i) :
    k ≤ (M y ∩ P i).card := by
  by_contra! no
  obtain ⟨a,b⟩ := mem_sdiff.mp hx
  apply b
  refine mem_filter.mpr ⟨a,i,hi,lt_of_le_of_lt (card_le_card ?_) no⟩
  intro z hz
  simp only [mem_filter,Finset.mem_coe] at hz
  exact mem_inter.mpr hz

theorem thick_count (cert : ∀ y, ∀ x ∈ M y, ∃ i j L R, Cut N (P i) (D j) y x L R)
    (pl : PrivateBound (fun i => (P i : Set X)) n)
    (pr : PrivateBound (fun j => (D j : Set Y)) m) (h k : ℕ) :
    h*(∑ y, (M y).card) ≤
      h*(Fintype.card Y*(2*k*n) + Fintype.card X * (2*(h+1)*m)) +
        (h+1)*(∑ j, ∑ i, fragments N (thick P M k) (P i) (D j)) := by
  have loss (y : Y) : ((M y) \ thick P M k y).card ≤ 2*k*n := by
    refine le_trans (card_le_card ?_) (pl.short_card (M y) k)
    intro x hx
    obtain ⟨pos,off⟩ := mem_sdiff.mp hx
    exact Classical.byContradiction fun neg => off (mem_sdiff.mpr ⟨pos,neg⟩)
  have sum := sum_le_sum (s := univ) fun y _ => loss y
  rw [sum_const,card_univ,smul_eq_mul] at sum
  exact (fragment_count (A := thick P M k) (fun _ => sdiff_subset) cert pr h).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right sum _)) _)

end Erdos917.ColumnElim
