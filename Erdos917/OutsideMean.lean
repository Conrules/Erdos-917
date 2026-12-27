import Erdos917.OutsideCount

/-!
# Estimating the total charge from the one-sided second moment
-/

namespace Erdos917.Avoiding
open Finset SimpleGraph EdgeRows Rooted
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {X Y B : Finset V} {m k : ℕ} {δ : ℝ}

theorem normalize (X Y : Finset V)
    (fit : (m:ℝ)*(1+k) ≤ δ^2*Fintype.card V) :
    (m:ℝ)*((Y.card:ℝ)*X.card+(X.card:ℝ)^2*k) ≤
      (Fintype.card V:ℝ)*(δ*Fintype.card V)^2 := by
  let n := (Fintype.card V : ℝ)
  have hx : (X.card:ℝ) ≤ n := Nat.cast_le.mpr (card_le_univ _)
  have hy : (Y.card:ℝ) ≤ n := Nat.cast_le.mpr (card_le_univ _)
  calc
    _ ≤ (m:ℝ)*(n*n+n^2*k) := by gcongr
    _ = m*(1+(k:ℝ))*n^2 := by ring
    _ ≤ δ^2*Fintype.card V*n^2 := mul_le_mul_of_nonneg_right fit (sq_nonneg _)
    _ = _ := by unfold n; ring

theorem left_count (l : Limit G B X m) (r : TraceBound G Y k) (pos : 0 < δ)
    (size : 0 < Fintype.card V) (fit : (m:ℝ)*(1+k) ≤ δ^2*Fintype.card V) :
    (∑ y ∈ Y, ((targets G X Y B y).card : ℝ)) ≤ δ*(Fintype.card V:ℝ)^2 := by
  let d := δ*(Fintype.card V:ℝ)
  have enough := (target_moment l r).trans (normalize X Y fit)
  have one (y : V) (_ : y ∈ Y) :
      2*d*((targets G X Y B y).card : ℝ) ≤ ((targets G X Y B y).card : ℝ)^2+d^2 := by
    linarith only [sq_nonneg (((targets G X Y B y).card : ℝ)-d)]
  have all := sum_le_sum one
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at all
  have len := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_univ Y) : (Y.card:ℝ) ≤ Fintype.card V) (sq_nonneg d)
  have dp : 0 < d := mul_pos pos (Nat.cast_pos.mpr size)
  apply le_of_mul_le_mul_left _ (show 0 < 2*d by positivity)
  unfold d at all len ⊢
  linarith only [enough,all,len]

end Erdos917.Avoiding
