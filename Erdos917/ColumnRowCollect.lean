import Erdos917.ColumnRowRank

/-!
# Collecting positions over the witnesses that see their rows often
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} {N A M W : Y → Finset X} {U : Finset X}
  {P : I → Finset X} {Q : Finset Y} {D : J → Finset Y}
  {i : I} {j : J} {y : Y} {x : X} {L : X → Prop} {R : Y → Prop}
  {h k m n : ℕ}
  [Fintype X] [Fintype Y]

noncomputable def sparseAt (D : J → Finset Y) (N : Y → Finset X) (h : ℕ) (x : X) :=
  short (fun j => (D j : Set Y)) (rowAt univ N x) (h+1)

omit [Fintype X] in
theorem sparseAt_mem (hy : y ∈ D j) (hx : x ∈ N y)
    (small : (rowAt (D j) N x).card < h+1) : y ∈ sparseAt D N h x := by
  refine mem_filter.mpr ⟨rowAt_mem.mpr ⟨mem_univ _,hx⟩,j,hy,?_⟩
  refine lt_of_le_of_lt (card_le_card ?_) small
  intro w hw
  simp only [mem_filter, Finset.mem_coe] at hw
  exact rowAt_mem.mpr ⟨hw.2,(rowAt_mem.mp hw.1).2⟩

variable [Fintype J]

theorem row_collect (sub : ∀ y, M y ⊆ N y)
    (T : J → Y → Finset X)
    (use : ∀ y, ∀ x ∈ M y, ∃ j, y ∈ D j ∧
      (h+1 ≤ (rowAt (D j) N x).card → x ∈ T j y)) :
    (∑ y, (M y).card) ≤
      (∑ x, (sparseAt D N h x).card) + ∑ j, ∑ y ∈ D j, (T j y).card := by
  have cover (x : X) : rowAt univ M x ⊆
      sparseAt D N h x ∪ univ.biUnion (fun j => rowAt (D j) (T j) x) := by
    intro y hy
    have hy' := (rowAt_mem.mp hy).2
    obtain ⟨j,hj,keep⟩ := use y x hy'
    rcases lt_or_ge (rowAt (D j) N x).card (h+1) with few|many
    · exact mem_union_left _ (sparseAt_mem hj (sub y hy') few)
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,rowAt_mem.mpr ⟨hj,keep many⟩⟩)
  have b (x : X) : (rowAt univ M x).card ≤
      (sparseAt D N h x).card + ∑ j, (rowAt (D j) (T j) x).card :=
    (card_le_card (cover x)).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have t := sum_le_sum (s := univ) fun x _ => b x
  rw [rowAt_sum,sum_add_distrib] at t
  refine t.trans (Nat.add_le_add_left ?_ _)
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun j _ => rowAt_sum (D j) (T j))

end Erdos917.ColumnElim
