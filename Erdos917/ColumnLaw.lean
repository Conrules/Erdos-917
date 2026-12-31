import Erdos917.ColumnScalar

/-!
# The counting inequality for scalar certificates
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y J D F : Type*}
  [AddCommGroup D] [Module ℚ D] [FiniteDimensional ℚ D]
  [AddCommGroup F] [Module ℚ F] [FiniteDimensional ℚ F]
  {N M : Y → Finset X} {Q : J → Finset Y} {a : Y → X → D} {b : J → Y → X → F}
  [Fintype X] [Fintype Y] [Fintype J]

/-- The local spaces for a are charged once per column, independently of
how many witnesses use that column. The error space for b is charged once
per witness. -/
theorem scalar_count (sub : ∀ y, M y ⊆ N y)
    (cert : ∀ y, ∀ x ∈ M y, ∃ j, y ∈ Q j ∧ Isolate (Q j) N a (b j) y x)
    {m : ℕ} (p : PrivateBound (fun j => (Q j : Set Y)) m) (k : ℕ) :
    k * (∑ y, (M y).card) ≤
      k * ((k+1) * (∑ y, finrank ℚ (rows (a y) (N y))) + Fintype.card X * m) +
      2 * ((k+1) * (∑ j, finrank ℚ (errorSpace (b j))) + Fintype.card J * Fintype.card X) := by
  let A : J → Y → Finset X := fun j y =>
    (M y).filter fun x => Isolate (Q j) N a (b j) y x
  have loc (j : J) : ∀ y ∈ Q j, ∀ x ∈ A j y, Isolate (Q j) N a (b j) y x :=
    fun _ _ _ hx => (mem_filter.mp hx).2
  choose B cost rep using fun j => assemble (loc j)
  have sch : Scheme Q N M a A (fun j => target (Q j) (A j)) B := by
    refine ⟨sub, ?_, rep, fun j P => target_free (Q j) (A j) P⟩
    intro y x hx
    obtain ⟨j, hy, h⟩ := cert y x hx
    exact ⟨j, hy, mem_filter.mpr ⟨hx, h⟩⟩
  have le := sum_le_sum (s := univ) fun j _ => cost j
  have bound := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (k+1) le)
  have total := sch.count p k
  rw [Nat.mul_add 2] at total ⊢
  omega

end Erdos917.ColumnElim
