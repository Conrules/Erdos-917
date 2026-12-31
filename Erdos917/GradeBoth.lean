import Erdos917.GradeRatio

/-!
# A pair of price tests from the same set of certified edges
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  {P : I → Finset X} {Q : J → Finset Y} {N M : Y → Finset X}
  {U g n m e : ℕ}

/-- The two tests retain the same edge count. -/
def BothPrices (a b p j n m E : ℕ) : Prop :=
  E ≤ a*b ∧ PriceTest a b p j n m E ∧ PriceTest b a j p m n E

/-- Unmarked edges may participate in the bridge test. -/
theorem both_prices (sub : ∀ y, M y ⊆ N y)
    (cert : ∀ y, ∀ x ∈ M y, ∃ i j L Z, Cut N (P i) (Q j) y x L Z)
    (p : PrivateBound (fun i => (P i : Set X)) n)
    (q : PrivateBound (fun j => (Q j : Set Y)) m) :
    BothPrices (Fintype.card X) (Fintype.card Y) (Fintype.card I) (Fintype.card J)
      n m (∑ y, (M y).card) := by
  let D := fun x => univ.filter fun y => x ∈ M y
  have edge (x : X) (y : Y) : y ∈ D x ↔ x ∈ M y := by simp [D]
  have same : (∑ y, (M y).card) = ∑ x, (D x).card := by
    unfold D
    simp only [card_filter]
    rw [sum_comm (s := univ (α := X))]
    simp
  refine ⟨?_, price_test ?_ p q, ?_⟩
  · have k := blanks_total M
    omega
  · intro y x hx
    obtain ⟨i,j,L,R,h⟩ := cert y x hx
    exact ⟨i,j,L,R,h.left,h.right,hx,h.yes,h.no,
      fun v hv w hw e => h.agree v hv w hw (sub w e)⟩
  · rw [same]
    apply price_test _ q p
    intro x y hy
    obtain ⟨i,j,L,R,h⟩ := cert y x ((edge x y).mp hy)
    refine ⟨j,i,(fun w => ¬R w),(fun v => ¬L v),h.right,h.left,hy,h.no,
      fun no => no h.yes,?_⟩
    intro w hw v hv e ne
    exact not_congr (h.agree v hv w hw (sub w ((edge v w).mp e)) ne.symm).symm


end Erdos917.ColumnElim
