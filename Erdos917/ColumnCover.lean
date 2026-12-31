import Erdos917.ColumnTwice

/-!
# Summing repeated positions and private positions
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]
  {Q : J → Finset Y} {R N M : Y → Finset X}
  {A : J → Y → Finset X} {m : ℕ}

/-- All columns that a witness singles out in row x. -/
noncomputable def alone (Q : J → Finset Y) (R : Y → Finset X) (x : X) : Finset Y :=
  univ.filter fun y => x ∈ R y ∧
    ∃ j, y ∈ Q j ∧ ∀ z ∈ Q j, x ∈ R z → z = y

omit [Fintype X] in
theorem alone_le (h : PrivateBound (fun j => (Q j : Set Y)) m) (R : Y → Finset X)
    (x : X) : (alone Q R x).card ≤ m := by
  apply h
  intro y hy
  obtain ⟨_, _, j, yj, uniq⟩ := mem_filter.mp hy
  refine ⟨j, yj, ?_⟩
  intro z hz zQ
  exact uniq z zQ (mem_filter.mp hz).2.1

theorem alone_sum (h : PrivateBound (fun j => (Q j : Set Y)) m) (R : Y → Finset X) :
    (∑ y, (univ.filter fun x => y ∈ alone Q R x).card) ≤ Fintype.card X * m := by
  calc
    _ = ∑ x, (alone Q R x).card := by
      have count (f : X → Prop) [DecidablePred f] :
          (univ.filter f).card = ∑ x, if f x then 1 else 0 := by simp
      simp only [count]
      rw [sum_comm]
      simp
    _ ≤ ∑ _ : X, m := sum_le_sum fun x _ => alone_le h R x
    _ = _ := by simp

/-- Positions reached twice for one witness, restricted to that witness. -/
noncomputable def twiceAt (Q : J → Finset Y) (R : Y → Finset X)
    (A : J → Y → Finset X) (j : J) (y : Y) : Finset X :=
  if y ∈ Q j then shared (· ≠ ·) (Q j) R (A j) y else ∅

theorem cover_one (sub : ∀ y, M y ⊆ N y) (tr : ∀ y, R y ⊆ N y)
    (assign : ∀ y, ∀ x ∈ M y, x ∈ R y → ∃ j, y ∈ Q j ∧ x ∈ A j y) (y : Y) :
    (M y).card + (R y).card ≤ (N y).card +
      (univ.filter fun x => y ∈ alone Q R x).card + ∑ j, (twiceAt Q R A j y).card := by
  let lost := N y \ R y
  let singles := univ.filter fun x => y ∈ alone Q R x
  let more := fun j => twiceAt Q R A j y
  have inc : M y ⊆ (lost ∪ singles) ∪ univ.biUnion more := by
    intro x hx
    by_cases hr : x ∈ R y
    · obtain ⟨j, hy, ha⟩ := assign y x hx hr
      by_cases other : ∃ z ∈ Q j, z ≠ y ∧ x ∈ R z
      · refine mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨j, mem_univ _, ?_⟩))
        simp only [more, twiceAt, if_pos hy]
        exact mem_shared.mpr ⟨ha, other⟩
      · refine mem_union.mpr (Or.inl (mem_union.mpr (Or.inr ?_)))
        refine mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hr, j, hy, ?_⟩⟩
        intro z hz hzx
        exact Classical.byContradiction fun ne => other ⟨z, hz, ne, hzx⟩
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
        (mem_sdiff.mpr ⟨sub y hx, hr⟩))))
  have cost := (card_le_card inc).trans (card_union_le _ _)
  have u := card_union_le lost singles
  have v : (univ.biUnion more).card ≤ ∑ j, (twiceAt Q R A j y).card := card_biUnion_le
  have b : lost.card + (R y).card = (N y).card := card_sdiff_add_card_eq_card (tr y)
  change (M y).card + (R y).card ≤ (N y).card + singles.card + _
  omega

theorem cover_sum (sub : ∀ y, M y ⊆ N y) (tr : ∀ y, R y ⊆ N y)
    (assign : ∀ y, ∀ x ∈ M y, x ∈ R y → ∃ j, y ∈ Q j ∧ x ∈ A j y)
    (h : PrivateBound (fun j => (Q j : Set Y)) m) :
    (∑ y, (M y).card) + ∑ y, (R y).card ≤ (∑ y, (N y).card) +
      Fintype.card X * m + ∑ j, ∑ y ∈ Q j, (shared (· ≠ ·) (Q j) R (A j) y).card := by
  have bd := sum_le_sum (s := univ) (fun y _ => cover_one sub tr assign y)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib,
    sum_comm (f := fun y j => (twiceAt Q R A j y).card)] at bd
  refine bd.trans (Nat.add_le_add (Nat.add_le_add_left (alone_sum h R) _) ?_)
  refine sum_le_sum fun j _ => le_of_eq ?_
  simp only [twiceAt, apply_ite Finset.card, card_empty]
  simp

end Erdos917.ColumnElim
