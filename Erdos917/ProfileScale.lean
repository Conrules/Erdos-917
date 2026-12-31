import Erdos917.ProfileBudget

/-!
# Scaling the common error budget by the size of the largest part
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open ColumnElim
variable {a n m r g δ η q : ℝ}

theorem charge_le (ha : 0 ≤ a) (hn : 1 ≤ n) (an : a ≤ n)
    (δ0 : 0 < δ) (big : 2 ≤ δ*n) (small : 8/g ≤ δ)
    (matching : (8*g^3+8*(g+1))*(30*m) ≤ δ*n)
    (cuts : r ≤ 11*δ*n) :
    charge a n g m δ r ≤ 29*δ*n^2 := by
  have first : 8*(1/g)*a^2 ≤ δ*n^2 := by
    rw [show 8*(1/g) = 8/g by ring]
    exact mul_le_mul small (pow_le_pow_left₀ ha an 2) (sq_nonneg _) δ0.le
  have dn : 0 ≤ δ*n := by linarith only [big]
  have mixed := (mul_le_mul_of_nonneg_left matching ha).trans
    (mul_le_mul_of_nonneg_right an dn)
  have rc := (mul_le_mul_of_nonneg_left cuts ha).trans
    (mul_le_mul_of_nonneg_right an (by linarith only [dn] : 0 ≤ 11*δ*n))
  have two := big.trans ((mul_one (δ*n)).ge.trans (mul_le_mul_of_nonneg_left hn dn))
  unfold charge ColumnElim.allowance
  linarith only [first,mixed,rc,two]

theorem charge_fit (ha : 0 ≤ a) (an : a ≤ n) (size : n ≤ 4*a)
    (hη : 0 < η) (margin : η ≤ q) (δ0 : 0 < δ)
    (pay : 464*δ ≤ η^2*(1/6710886400))
    (fee : charge a n g m δ r ≤ 29*δ*n^2) :
    charge a n g m δ r ≤ a^2*q^2*(1/6710886400) := by
  have upper := pow_le_pow_left₀ (ha.trans an) size 2
  have grow := pow_le_pow_left₀ hη.le margin 2
  have k := mul_le_mul_of_nonneg_left upper δ0.le
  have j := mul_le_mul_of_nonneg_left pay (sq_nonneg a)
  have h := mul_le_mul_of_nonneg_left grow (sq_nonneg a)
  linarith only [fee,k,j,h]

end Erdos917.Profile
