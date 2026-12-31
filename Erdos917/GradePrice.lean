import Erdos917.GradeBase

/-!
# Integer weights for successive rank increments
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {l i t h : ℕ}

/-- A rounded multiple of the reciprocal density, less the baseline l. -/
def price (l i : ℕ) := l * (l - (i+1)) / (i+1)

theorem price_le (l i : ℕ) : (i+1) * price l i ≤ l * (l - (i+1)) :=
  Nat.mul_div_le _ _

theorem price_cap (l i : ℕ) : price l i ≤ l * l :=
  (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

theorem price_lower (hi : i < l) :
    l * l ≤ (i+1) * (price l i + (l+1)) := by
  have b := Nat.mod_add_div (l * (l-(i+1))) (i+1)
  have e := Nat.mod_lt (l * (l-(i+1))) (Nat.succ_pos i)
  have f := Nat.mul_le_mul_left l (show i+1 ≤ l from hi)
  unfold price
  rw [Nat.mul_add, Nat.mul_add (i+1) l, Nat.mul_one, Nat.mul_comm (i+1) l]
  have u : l*(l-(i+1)) + (i+1)*l = l*l := by
    rw [Nat.mul_comm (i+1) l, Nat.mul_sub]
    omega
  rw [Nat.mul_comm (i+1) l] at u
  have v : l * (l - (i+1)) ≤ (i+1) * (l * (l-(i+1))/(i+1)) + (i+1) := by
    apply le_trans b.symm.le
    rw [Nat.add_comm]
    exact Nat.add_le_add_left e.le _
  omega

theorem scale_order {u v w z : ℕ} (p : u ≤ v)
    (old : w + max i 1 * u ≤ z + max i 1 * v) :
    w + (i+1) * u ≤ z + (i+1) * v := by
  have k : max i 1 ≤ i+1 := by omega
  have e := Nat.mul_le_mul_left ((i+1)-max i 1) p
  rw [Nat.sub_mul, Nat.sub_mul] at e
  have d := Nat.mul_le_mul_right u k
  have d' := Nat.mul_le_mul_right v k
  omega

theorem price_step {r s a k m n : ℕ} (hh : 1 ≤ h) (hi : i < l)
    (c : n ≤ a) (inc : h*l*s + h*(i+1)*k ≤
      h*l*r + h*(i+1)*m + h*(i+1)*a + (l-(i+1))*n) :
    h*(l*l)*s + (i+1)*(h*l*k) + (i+1)*((h-1)*(price l i*a)) ≤
      h*(l*l)*r + (i+1)*(h*l*m) + h*(l*l)*a := by
  have b := Nat.mul_le_mul_left l (inc.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ c) _))
  have d := Nat.mul_le_mul_right a (Nat.mul_le_mul_left (h-1) (price_le l i))
  have e : h*(i+1)+(l-(i+1))+(h-1)*(l-(i+1)) = h*l := by
    rw [Nat.sub_mul, one_mul]
    have lin := Nat.mul_le_mul_left h (show i+1 ≤ l from hi)
    have lin' := Nat.mul_le_mul_right (l-(i+1)) hh
    rw [one_mul] at lin'
    have comb := Nat.mul_sub h l (i+1)
    omega
  have f := congrArg (fun z => l*z*a) e
  rw [Nat.mul_add, Nat.mul_add l (_ + _) _, Nat.mul_add l (_ + _) _, Nat.mul_add l (_ * r) _] at b
  rw [Nat.mul_add l (_ + _) _, Nat.mul_add l (h * (i+1)) _, Nat.add_mul, Nat.add_mul] at f
  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at b d f ⊢
  omega


end Erdos917.ColumnElim
