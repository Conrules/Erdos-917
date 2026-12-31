import Erdos917.TollLine
import Erdos917.TollBudget

/-!
# A nonuniform bound for isolated entries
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
  {B : ℕ} {v w : Y → X → ℕ} {z : J → ℕ} {u : Y → ℕ}

theorem toll_isolate (sub : ∀ y, M y ⊆ N y)
    (p : PrivateBound (fun j => (Q j : Set Y)) m)
    (cap : ∀ y x, v y x ≤ B)
    (cert : ∀ y, ∀ x ∈ M y, ∃ j, y ∈ Q j ∧ v y x ≤ z j ∧ Isolate (Q j) N a (b j) y x)
    (hh : 1 ≤ h) (hl : 1 ≤ l)
    (slope : ∀ y, ∀ x ∈ M y, ∀ i < l, w y x ≤ (u y)^2*i + v y x*price l i) :
    (h-1) * (∑ y, ∑ x ∈ M y, w y x) ≤
      (h-1) * (∑ y, (u y)^2 * (l * finrank ℚ (rows (a y) (M y)))) +
      tollBudget l h m B z b := by
  have loc : ∀ y, ∀ x ∈ M y, ∃ j, y ∈ Q j ∧ v y x ≤ z j ∧ Isolate (Q j) M a (b j) y x := by
    intro y x hx
    obtain ⟨j, yj, vz, c, L, z, eq⟩ := cert y x hx
    exact ⟨j,yj,vz,c,L,z,fun w hw v hv => eq w hw v (sub w hv)⟩
  let H : ∀ y, Chain l (a y) (M y) := fun y =>
    Classical.choice (make_chain l hl (a y) (M y))
  have t := toll_total H p cap loc hh hl
  apply (Nat.mul_le_mul_left (h-1) (table_toll H slope)).trans
  rw [Nat.mul_add]
  exact Nat.add_le_add_left t _


end Erdos917.ColumnElim
