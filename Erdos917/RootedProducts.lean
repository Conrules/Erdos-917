import Erdos917.RootedLow

/-!
# A product condition on almost all ordered pairs in any retained neighborhood
-/

namespace Erdos917.Rooted
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {H : Finset V} {v : V} {w d : ℝ}

theorem cubic_comparison {b s d : ℝ} (nn : 0 ≤ b) (bs : b ≤ s) (hd : 0 < d) :
    3*d^2*b ≤ b*s^2 + 2*d^3 := by
  have m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn bs 2) nn
  linarith only [m,mul_nonneg (sq_nonneg (b-d)) (show 0 ≤ b+2*d by positivity)]

variable [Fintype V]

theorem low_bound (crit : EdgeCritical G 5) (le : F ≤ G)
    (sub : H ⊆ outNbr G v) (hw : 0 ≤ w) (hd : 0 < d)
    (fit : w*(H.card : ℝ)^2 ≤ d^3) :
    ∑ y ∈ H, ((low G F H w y).card : ℝ) ≤ d*H.card := by
  have one (y : V) (_ : y ∈ H) :
      3*d^2*((low G F H w y).card : ℝ) ≤
        ((low G F H w y).card : ℝ)*deg F H y^2 + 2*d^3 :=
    cubic_comparison (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) hd
  have both := sum_le_sum one
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at both
  have bound := sum_le_sum (s:=H) fun _ ha => low_row crit le sub hw ha
  rw [low_flip,sum_const,nsmul_eq_mul] at bound
  apply le_of_mul_le_mul_left _ (show 0 < 3*d^2 by positivity)
  linarith only [both,bound,mul_le_mul_of_nonneg_left fit (Nat.cast_nonneg (α:=ℝ) H.card)]

end Erdos917.Rooted
