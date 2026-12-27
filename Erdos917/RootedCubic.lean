import Erdos917.RootedCross

/-!
# A cubic moment of common-neighbor counts
-/

namespace Erdos917.Rooted
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {H : Finset V} {v : V} {m : ℕ}

theorem cubic_bound (crit : EdgeCritical G 5) (sub : H ⊆ outNbr G v)
    (small : ∀ y ∈ H, TraceBound G (within G H y) m) :
    ∑ y ∈ H, deg G H y ^ 3 ≤ ((m:ℝ)^2+m+2)*(H.card : ℝ)^3 := by
  have cap := cross_bound crit sub (Subset.refl H) (Subset.refl H) small small
  have one (y : V) (_ : y ∈ H) :
      deg G H y ^ 3 ≤ deg G H y*(deg G H y ^ 2 - (m+2:ℝ)*deg G H y)+
        (m+2:ℝ)*(H.card : ℝ)^2 := by
    have sq := pow_le_pow_left₀ (deg_nonneg G H y) (deg_le G H y) 2
    linarith only [mul_le_mul_of_nonneg_left sq (show 0 ≤ (m:ℝ)+2 by positivity)]
  have all := sum_le_sum one
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at all
  linarith only [all,cap]

omit [Fintype V] in
theorem cubic_mean (G : SimpleGraph V) (H : Finset V) {d : ℝ} (pos : 0 < d)
    (cap : ∑ y ∈ H, deg G H y ^ 3 ≤ (H.card : ℝ)*d^3) :
    ∑ y ∈ H, deg G H y ≤ (H.card : ℝ)*d := by
  have one (y : V) (_ : y ∈ H) :
      3*d^2 * deg G H y ≤ deg G H y^3 + 2*d^3 := by
    have nn := deg_nonneg G H y
    linarith only [mul_nonneg (sq_nonneg (deg G H y-d))
      (show 0 ≤ deg G H y+2*d by positivity)]
  have all := sum_le_sum one
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at all
  apply le_of_mul_le_mul_left _ (show 0 < 3*d^2 by positivity)
  linarith only [all,cap]

theorem local_bound (crit : EdgeCritical G 5) (sub : H ⊆ outNbr G v)
    (small : ∀ y ∈ H, TraceBound G (within G H y) m)
    {d : ℝ} (pos : 0 < d)
    (fit : ((m:ℝ)^2+m+2)*(H.card : ℝ)^2 ≤ d^3) :
    ∑ y ∈ H, deg G H y ≤ (H.card : ℝ)*d := by
  apply cubic_mean G H pos
  linarith only [cubic_bound crit sub small,
    mul_le_mul_of_nonneg_left fit (Nat.cast_nonneg (α := ℝ) H.card)]

end Erdos917.Rooted
