import Mathlib.Tactic.Linarith
import Erdos917.GradeRisk

/-!
# Eliminating an auxiliary scale in the missing-pair bound
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {a b p j n m U g u v w e : ℕ}

theorem shrink_scale {A B D Z z : ℕ} (le : z ≤ Z) (h : A*Z ≤ D+B*Z) :
    A*z ≤ D+B*z := by
  rcases le_total A B with lo|hi
  · exact (Nat.mul_le_mul_right _ lo).trans (Nat.le_add_left _ _)
  have k := Nat.mul_le_mul_right (Z-z) hi
  rw [Nat.mul_sub, Nat.mul_sub] at k
  have h' := Nat.mul_le_mul_left A le
  omega

theorem charge_scale {A B C Z : ℕ} (hU : 0 < U)
    (lower : a^2*U ≤ Z)
    (upper : A*b*Z ≤ A*(a*U^2) + 4*A*(g+1)*n*a*b*U + B*U^2 + C*Z)
    (he : e + U + 4*(g+1)*n*b ≤ a*b) :
    A*a*e ≤ B*U + C*a^2 := by
  have t := shrink_scale lower upper
  have h := Nat.mul_le_mul_left (A*a*U) he
  apply Nat.le_of_mul_le_mul_right _ hU
  linarith only [h,t]

theorem square_from_tests {R S T : ℕ} (pos : T = 0 → R = 0)
    (tests : ∀ u v : ℕ, 2*R*u*v ≤ S*u^2 + T*v^2) :
    R^2 ≤ S*T := by
  rcases Nat.eq_zero_or_pos T with z|p
  · simp [pos z]
  apply Nat.le_of_mul_le_mul_right _ p
  linarith only [tests T R]


end Erdos917.ColumnElim
