import Erdos917.GreedyCubic

/-!
# Boundary cases for the corrected four-clique cost

The older lower bound with shift 1.6 is enough by itself in
each of the three cases where a substitution could lose its sign.
-/

namespace Erdos917

theorem coupled_small {n r d : ℝ} (room : r ≤ n)
    (small : (5/3)*n-r-2*d ≤ 0.113*n) :
    0.3682*n^2 ≤ r^2/2+(n-r)*d := by
  linarith only [mul_le_mul_of_nonneg_left small (sub_nonneg.mpr room),
    sq_nonneg (r-0.65*n+0.015*n),sq_nonneg (r-0.65*n),sq_nonneg n]

private theorem boundary_square {n R u h : ℝ} (hn : 0 ≤ n) (hh : 0 ≤ h)
    (bad : 1.5*h+0.1*n ≤ u ∨ 0.875*n-0.5*R+0.5*h ≤ 3.5*u ∨
      0.625*n-1.5*R+1.5*h ≤ 4*u) :
    0 ≤ 0.0093*n^2+R^2+h*(u-0.175*n+0.5*R) := by
  rcases bad with a | b | c
  · linarith only [mul_le_mul_of_nonneg_left a hh,sq_nonneg (R+0.25*h),
      sq_nonneg (h-0.0375*n),sq_nonneg h,sq_nonneg n]
  · linarith only [mul_le_mul_of_nonneg_left b hh,sq_nonneg (R+5*h/28),
      sq_nonneg h,sq_nonneg n,mul_nonneg hh hn]
  linarith only [mul_le_mul_of_nonneg_left c hh,sq_nonneg (R+0.0625*h),
    sq_nonneg (h-0.0375*n),sq_nonneg h,sq_nonneg n]

theorem coupled_boundary {n r d u : ℝ} (hn : 0 ≤ n)
    (large : 0.113*n ≤ (5/3)*n-r-2*d)
    (bad : 1.5*((5/3)*n-r-2*d) ≤ u ∨ 2*n-r-d ≤ 3.5*u ∨ 4*n-3*(r+d) ≤ 4*u) :
    0.3682*n^2 ≤ r^2/2+(n-r)*d+u*(1.6*n-r-2*d) := by
  have hh : 0 ≤ 1.6*n-r-2*d := by linarith only [large,hn]
  have pay := boundary_square (R := r-0.65*n) (u := u) hn hh (by
    rcases bad with a | b | c
    · left; linarith only [a]
    · right; left; linarith only [b]
    right; right; linarith only [c])
  linarith only [pay]

end Erdos917
