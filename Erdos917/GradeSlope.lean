import Erdos917.GradeSquare
import Erdos917.GradeChain

/-!
# Linear estimates with a different coefficient at each column
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical



/-- A supporting inequality with integer parameters. -/
theorem price_tangent {l i : ℕ} (hi : i < l) (u v : ℕ) :
    2*u*v*l ≤ u^2*(i+1) + v^2*(price l i + (l+1)) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos i)
  have e : 2*((i+1)*u)*(l*v) ≤ ((i+1)*u)^2 + (l*v)^2 := by
    have base (x y : ℕ) : 2*x*y ≤ x^2 + y^2 := by
      have b : 2*x*y ≤ x*x + y*y := by
        rcases le_total x y with lt | lt
        · have a := Nat.mul_le_mul_right x lt
          have c := Nat.mul_le_mul_right y lt
          have d := Nat.mul_le_mul_left (y-x) lt
          rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm y x] at d
          rw [Nat.mul_comm y x] at a
          rw [Nat.mul_assoc, two_mul]
          omega
        · have a := Nat.mul_le_mul_right y lt
          have c := Nat.mul_le_mul_right x lt
          have d := Nat.mul_le_mul_left (x-y) lt
          rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm y x] at d
          rw [Nat.mul_comm y x] at c
          rw [Nat.mul_assoc, two_mul]
          omega
      simpa only [pow_two] using b
    exact base _ _
  have t := Nat.mul_le_mul_right (v^2) (price_lower hi)
  rw [mul_pow l, pow_two l] at e
  change (i+1) * (2*u*v*l) ≤ (i+1) * (u^2*(i+1) + v^2*(price l i + (l+1)))
  rw [Nat.mul_add]
  simp only [pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at e t ⊢
  omega

theorem price_line {l i u v w : ℕ} (hi : i < l)
    (slope : w + u^2 + v^2*(l+1) ≤ 2*u*v*l) :
    w ≤ u^2*i + v^2*price l i := by
  have b := slope.trans (price_tangent hi u v)
  rw [Nat.mul_add (u^2) i, Nat.mul_one, Nat.mul_add (v^2) (price l i)] at b
  omega


end Erdos917.ColumnElim
