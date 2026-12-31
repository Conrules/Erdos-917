import Erdos917.GradePrice

/-!
# Keeping the dimension surplus as the prices decrease
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {l i t h : ℕ}

/-- r is the current dimension, v the number of independent marks
already exposed, k the number of rows seen and f the initial dimension. -/
def Paid (l h i r v k f w : ℕ) : Prop :=
  h*(l*l)*r + max i 1 * ((h-1)*w) ≤
    h*(l*l)*v + max i 1 * (h*(l*l)*f + h*l*k)

theorem paid_zero (l h f : ℕ) : Paid l h 0 f 0 0 f 0 := by simp [Paid]

theorem Paid.next {r v k f w s a m n : ℕ}
    (prev : Paid l h i r v k f w) (ind : v ≤ r) (hh : 1 ≤ h) (hi : i < l)
    (c : n ≤ a) (inc : h*l*s + h*(i+1)*k ≤
      h*l*r + h*(i+1)*m + h*(i+1)*a + (l-(i+1))*n) :
    Paid l h (i+1) s (v+a) m f (w + price l i*a) := by
  unfold Paid at prev ⊢
  have non : (h-1)*w ≤ h*(l*l)*f + h*l*k := by
    have g := Nat.mul_le_mul_left (h*(l*l)) ind
    exact Nat.le_of_mul_le_mul_left
      (show max i 1 * ((h-1)*w) ≤ max i 1 * (h*(l*l)*f + h*l*k) by omega)
      (by omega)
  have a0 := scale_order non prev
  have a1 := price_step hh hi c inc
  rw [Nat.mul_add (i+1)] at a0
  rw [max_eq_left (show 1 ≤ i+1 by omega), Nat.mul_add (h-1), Nat.mul_add (i+1),
    Nat.mul_add (h*(l*l)), Nat.mul_add (i+1)]
  omega

theorem Paid.finish {r v k f w : ℕ}
    (prev : Paid l h l r v k f w) (ind : v ≤ r) (hl : 1 ≤ l) :
    (h-1)*w ≤ h*(l*l)*f + h*l*k := by
  unfold Paid at prev
  rw [max_eq_left hl] at prev
  have g := Nat.mul_le_mul_left (h*(l*l)) ind
  exact Nat.le_of_mul_le_mul_left (by omega : l * ((h-1)*w) ≤ l * (h*(l*l)*f + h*l*k)) hl


end Erdos917.ColumnElim
