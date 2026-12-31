import Erdos917.GradeBoth

/-!
# Testing every eligible subset of columns with the same witness budgets
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  {P : I → Finset X} {Q : J → Finset Y} {N M : Y → Finset X}
  {n m p j : ℕ}
  {A : Y → Prop}

/-- A column subset test, including subsets selected after inspecting
the degrees. Columns outside the subset do not count against the budget. -/
def Subtest (M : Y → Finset X) (A : Y → Prop) (p j n m : ℕ) : Prop :=
  ∀ S : Finset Y, (∀ y ∈ S, A y) →
    PriceTest (Fintype.card X) S.card p j n m (∑ y ∈ S, (M y).card)

noncomputable def onSubset (S : Finset Y) (Q : J → Finset Y) (j : J) : Finset S :=
  univ.filter (fun y => y.val ∈ Q j)

omit [Fintype Y] [Fintype J] in
theorem subset_private (q : PrivateBound (fun j => (Q j : Set Y)) m)
    (S : Finset Y) : PrivateBound (fun j => (onSubset S Q j : Set S)) m := by
  intro T h
  have card := card_image_of_injective T (show Function.Injective (Subtype.val : S → Y)
    from Subtype.val_injective)
  rw [← card]
  apply q
  intro y hy
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  obtain ⟨j,hj,only⟩ := h v hv
  refine ⟨j,(mem_filter.mp hj).2,?_⟩
  intro z hz zj
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  exact congrArg Subtype.val (only w hw (mem_filter.mpr ⟨mem_univ _,zj⟩))

omit [Fintype Y] in
theorem subtest_of_cuts (cert : ∀ y, A y → ∀ x ∈ M y, ∃ i j L Z,
      Cut N (P i) (Q j) y x L Z)
    (sub : ∀ y, M y ⊆ N y)
    (p : PrivateBound (fun i => (P i : Set X)) n)
    (q : PrivateBound (fun j => (Q j : Set Y)) m) :
    Subtest M A (Fintype.card I) (Fintype.card J) n m := by
  intro S ok
  let R := fun y : S => M y.val
  have mark : ∀ y : S, ∀ x ∈ R y, ∃ i j L Z,
      Cut R (P i) (onSubset S Q j) y x L Z := by
    intro y x hx
    obtain ⟨i,j,L,Z,h⟩ := cert y.val (ok _ y.property) x hx
    refine ⟨i,j,L,(fun t : S => Z t.val),h.left,
      mem_filter.mpr ⟨mem_univ _,h.right⟩,hx,h.yes,h.no,?_⟩
    intro v hv w hw vw ne
    apply h.agree v hv w.val (mem_filter.mp hw).2 (sub _ vw)
    exact ne.imp_right fun bad eq => bad (Subtype.ext eq)
  have bound := price_test mark p (subset_private q S)
  rw [Fintype.card_coe] at bound
  have count : (∑ y, (R y).card) = ∑ y ∈ S, (M y).card :=
    sum_attach S (fun y => (M y).card)
  rwa [count] at bound


end Erdos917.ColumnElim
