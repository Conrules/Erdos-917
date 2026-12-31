import Erdos917.TollIsolate
import Erdos917.ColumnAligned

/-!
# Nonuniform costs for bridge cuts aligned off an exceptional list
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} {P : I → Finset X} {Q : J → Finset Y}
  {N M : Y → Finset X} {k H t m n l h B H₁ : ℕ} {r : X → ℕ} {u : Y → ℕ} {v w : Y → X → ℕ} {z : J → ℕ}
  [Fintype X] [Fintype Y] [Fintype I]
  [Fintype J]

/-- Cost per active row, with the sum of right witness prices. -/
def tollRow (l h m B Z : ℕ) := (h-1)*(l*(l*l*(B*(2*h*m)))) + Z*(h*l)

omit [Fintype I] [Fintype Y] in
theorem toll_zero (l h m B : ℕ) (z : J → ℕ) :
    tollBudget l h m B z (fun (_ : J) (_ : Y) (_ : X) => (0 : ℚ)) =
      tollRow l h m B (∑ j, z j) * Fintype.card X := by
  unfold tollBudget tollRow
  simp only [zero_cost, Nat.mul_zero, Nat.zero_add, ← Finset.sum_mul]
  ring

theorem toll_aligned {E : Y → Finset I}
    (cap : ∀ y x, v y x ≤ B)
    (cert : ∀ y, ∀ x ∈ M y, ∃ i j L R, v y x ≤ z j ∧
      Cut N (P i) (Q j) y x L R ∧ Aligned E (Q j) i R)
    (p : PrivateBound (fun j => (Q j : Set Y)) m) (hh : 1 ≤ h) (hl : 1 ≤ l)
    (slope : ∀ y, ∀ x ∈ M y, ∀ i < l, w y x ≤ (u y)^2*i + v y x*price l i) :
    (h-1) * (∑ y, ∑ x ∈ M y, w y x) ≤
      (h-1) * l * (∑ y, (u y)^2 * (E y).card) +
        tollRow l h m B (∑ j, z j) * Fintype.card X := by
  let b := fun (_ : J) (_ : Y) (_ : X) => (0 : ℚ)
  have sub : ∀ y, M y ⊆ N y := by
    intro y x hx
    obtain ⟨i,j,L,R,_,cut,_⟩ := cert y x hx
    exact cut.edge
  have loc : ∀ y, ∀ x ∈ M y, ∃ j, y ∈ Q j ∧ v y x ≤ z j ∧
      Isolate (Q j) N (traceVec P E) (b j) y x := by
    intro y x hx
    obtain ⟨i,j,L,R,vz,cut,ha⟩ := cert y x hx
    exact ⟨j,cut.right,vz,ha.corrects.isolates cut⟩
  apply (toll_isolate sub p cap loc hh hl slope).trans
  apply Nat.add_le_add _ (toll_zero l h m B z).le
  rw [Nat.mul_assoc (h-1), Finset.mul_sum _ _ l]
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro y _
  rw [Nat.mul_left_comm l]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (trace_rank P E M y))


end Erdos917.ColumnElim
