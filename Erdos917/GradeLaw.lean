import Erdos917.GradeLedger
import Erdos917.GradeSquare

/-!
# A quadratic estimate for isolated positions
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y J D : Type*}
  [AddCommGroup D] [Module ℚ D] [FiniteDimensional ℚ D]
  [Fintype X] [Fintype Y] [Fintype J]
  {l h m : ℕ} {Q : J → Finset Y} {A : J → Y → Finset X}
  {N M : Y → Finset X} {a : Y → X → D} {C : ∀ y, Chain l (a y) (N y)}
  {F : Type*} [AddCommGroup F] [Module ℚ F] [FiniteDimensional ℚ F]
  {b : J → Y → X → F}

/-- The positions can first be restricted to the marked ones.
The ranks are then computed on that restriction. -/
theorem graded_count (sub : ∀ y, M y ⊆ N y)
    (p : PrivateBound (fun j => (Q j : Set Y)) m)
    (cert : ∀ y, ∀ x ∈ M y, ∃ j, y ∈ Q j ∧ Isolate (Q j) N a (b j) y x)
    (hh : 1 ≤ h) (hl : 1 ≤ l) :
    (h-1) * (l * ∑ y, (M y).card)^2 ≤
      (l*(∑ y, finrank ℚ (rows (a y) (M y))) + ∑ y, (M y).card) *
      (charges l h m (Fintype.card X) (Fintype.card J) (∑ j, finrank ℚ (errorSpace (b j))) +
        (h-1)*((l+1)*∑ y, (M y).card)) := by
  have loc : ∀ y, ∀ x ∈ M y, ∃ j, y ∈ Q j ∧ Isolate (Q j) M a (b j) y x := by
    intro y x hx
    obtain ⟨j, yj, c, L, z, eq⟩ := cert y x hx
    exact ⟨j,yj,c,L,z,fun w hw v hv => eq w hw v (sub w hv)⟩
  let H : ∀ y, Chain l (a y) (M y) := fun y =>
    Classical.choice (make_chain l hl (a y) (M y))
  have t := graded_total H p loc hh hl
  have c := price_combine l h (fun i => volume univ (bands H i) M)
    (table_bill H univ M) t
  rw [volume_total H univ (fun y => Subset.refl (M y))] at c
  exact c


end Erdos917.ColumnElim
