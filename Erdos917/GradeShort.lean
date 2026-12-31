import Erdos917.GradeLocal

/-!
# Short traces in a band account for few marks
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y J D : Type*}
  [AddCommGroup D] [Module ℚ D] [FiniteDimensional ℚ D]
  [Fintype X] [Fintype Y] [Fintype J]
  {l h m : ℕ} {Q : J → Finset Y} {A : J → Y → Finset X}
  {N M : Y → Finset X} {a : Y → X → D} {C : ∀ y, Chain l (a y) (N y)}

/-- Columns whose occurrence in this band is seen fewer than h
times by some witness. -/
noncomputable def few (Q : J → Finset Y) (R : Y → Finset X) (h : ℕ) (x : X) :=
  short (fun j => (Q j : Set Y)) (univ.filter fun y => x ∈ R y) h

omit [Fintype X] [Fintype J] in
theorem few_of_short {x : X} {y : Y} {j : J} {R : Y → Finset X}
    (hy : y ∈ Q j) (hx : x ∈ R y) (low : ((Q j).filter fun z => x ∈ R z).card < h) :
    y ∈ few Q R h x := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx⟩, j, hy, ?_⟩
  apply lt_of_le_of_lt _ low
  apply card_le_card
  intro z hz
  have m := @Finset.mem_filter Y (fun v => v ∈ (Q j : Set Y))
    (fun _ => Classical.propDecidable _) (univ.filter fun v => x ∈ R v) z
  exact mem_filter.mpr ⟨(m.mp hz).2, (mem_filter.mp (m.mp hz).1).2⟩

omit [Fintype J] in
theorem few_bound (p : PrivateBound (fun j => (Q j : Set Y)) m) (R : Y → Finset X) (h : ℕ) :
    (∑ y, (univ.filter fun x => y ∈ few Q R h x).card) ≤ Fintype.card X * (2*h*m) := by
  have av : (∑ y, (univ.filter fun x => y ∈ few Q R h x).card) =
      ∑ x, (few Q R h x).card := by
    have ct (f : X → Prop) [DecidablePred f] :
        (univ.filter f).card = ∑ x, if f x then 1 else 0 := by simp
    simp only [ct]
    rw [sum_comm]
    simp
  rw [av]
  exact (sum_le_sum (s := univ) (fun x _ => p.short_card
    (univ.filter fun y => x ∈ R y) h)).trans_eq (by simp)

theorem band_cover (p : PrivateBound (fun j => (Q j : Set Y)) m)
    (R : Y → Finset X) (h : ℕ) (cover : ∀ y, ∀ x ∈ M y ∩ R y, y ∉ few Q R h x →
      ∃ j, y ∈ Q j ∧ x ∈ A j y) :
    volume univ R M ≤ Fintype.card X * (2*h*m) + ∑ j, volume (Q j) R (A j) := by
  let F (y : Y) (j : J) := if y ∈ Q j then A j y ∩ R y else ∅
  let E (y : Y) := univ.filter fun x => y ∈ few Q R h x
  have loc (y : Y) :
      (M y ∩ R y).card ≤ (E y).card + ∑ j, (F y j).card := by
    have inc : M y ∩ R y ⊆ E y ∪ univ.biUnion (F y) := by
      intro x hx
      apply mem_union.mpr
      by_cases b : y ∈ few Q R h x
      · exact Or.inl (mem_filter.mpr ⟨mem_univ _,b⟩)
      obtain ⟨j, yj, ha⟩ := cover y x hx b
      refine Or.inr (mem_biUnion.mpr ⟨j, mem_univ _, ?_⟩)
      simpa only [F, if_pos yj] using mem_inter.mpr ⟨ha,(mem_inter.mp hx).2⟩
    exact ((card_le_card inc).trans (card_union_le _ _)).trans
      (Nat.add_le_add_left card_biUnion_le _)
  have tot := sum_le_sum (s := univ) (fun y _ => loc y)
  rw [sum_add_distrib, sum_comm] at tot
  refine tot.trans (Nat.add_le_add (few_bound p R h) (sum_le_sum fun j _ => ?_))
  have f : (∑ y, (F y j).card) = volume (Q j) R (A j) := by
    unfold volume
    have e : (univ.filter fun y => y ∈ Q j) = Q j := by ext; simp
    simpa only [F, apply_ite Finset.card, card_empty, e] using
      (sum_filter (s := univ) (fun y => y ∈ Q j) (fun y => (A j y ∩ R y).card)).symm
  exact f.le


end Erdos917.ColumnElim
