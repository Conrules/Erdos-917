import Erdos917.GradeWeights

/-!
# Row weights from the total number of missing positions
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {a b p j n m U g u v w e : ℕ}

/-- A bounded weight at a row with d missing positions. -/
def exposure (a U d : ℕ) := a * (2*U - a*d)

theorem exposure_cap (a U d : ℕ) : exposure a U d ≤ a * (2*U) :=
  Nat.mul_le_mul_left _ (Nat.sub_le _ _)

theorem exposure_lower (a U d : ℕ) :
    a * (2*U) ≤ exposure a U d + a^2*d := by
  rw [exposure, Nat.mul_sub, pow_two, Nat.mul_assoc a a]
  omega

theorem exposure_cost (a U d : ℕ) : exposure a U d * d ≤ U^2 := by
  rw [exposure, show a*(2*U-a*d)*d = (2*U-a*d)*(a*d) by ac_rfl]
  generalize a*d = z
  rcases le_total z U with lt|lt
  · have k := Nat.mul_le_mul_left (U-z) lt
    have e : 2*U-z = U+(U-z) := by omega
    have le := Nat.mul_le_mul_left U lt
    have f : (U-z)*U + U*z = U^2 := by
      rw [Nat.mul_comm (U-z), Nat.mul_sub, pow_two]
      omega
    rw [e,Nat.add_mul]
    omega
  · by_cases hi : 2*U ≤ z
    · simp [Nat.sub_eq_zero_of_le hi]
    have e : z = (z-U)+U := by omega
    have cost := Nat.mul_le_mul_right (z-U) (show 2*U-z ≤ U by omega)
    have t : (2*U-z)*U + U*(z-U) = U^2 := by
      rw [Nat.mul_comm (2*U-z), ← Nat.mul_add,
        show 2*U-z+(z-U) = U by omega, pow_two]
    rw [show (2*U-z)*z = (2*U-z)*(z-U)+(2*U-z)*U by
      rw [← Nat.mul_add, ← e]]
    omega

variable {X : Type*} [Fintype X]

theorem exposure_sum (d : X → ℕ) (le : (∑ x, d x) ≤ U) :
    (Fintype.card X)^2 * U ≤ ∑ x, exposure (Fintype.card X) U (d x) := by
  have b := sum_le_sum (s := univ) fun x _ => exposure_lower (Fintype.card X) U (d x)
  rw [sum_const, card_univ, smul_eq_mul, sum_add_distrib, ← Finset.mul_sum] at b
  rw [show Fintype.card X * (Fintype.card X * (2*U)) =
    (Fintype.card X)^2 * U + (Fintype.card X)^2 * U by ring] at b
  have c := Nat.mul_le_mul_left ((Fintype.card X)^2) le
  omega


end Erdos917.ColumnElim
