import Erdos917.GreedyCubic

/-!
# The cubic certificate including external rows

The coefficient used for the internal cost is five quarters of
the one supplied by the opposite endpoint estimate. This uses
nonnegativity of the three excesses and avoids a loss when the
raw lower bound for the excess is negative.
-/

namespace Erdos917

private theorem exterior_shifted {n R X : ℝ} (hn : 0 ≤ n)
    (hr : R ≤ 0.142*n) (hx : -0.141*n ≤ X) :
    0 ≤ 0.001702287*n^3 + 0.055674*n^2*R - 0.062691*n^2*X - 1.449*n*R*X +
      R^2*(118.13325*n-105*R+148.25*X) + X^2*(71.73*n-3*R+48*X) := by
  have p : 80*n ≤ 118.13325*n-105*R+148.25*X := by linarith only [hn,hr,hx]
  have q : 64*n ≤ 71.73*n-3*R+48*X := by linarith only [hn,hr,hx]
  have flat : 0 ≤ 0.001702287*n^2 + 0.055674*n*R - 0.062691*n*X -
      1.449*R*X + 80*R^2 + 64*X^2 := by
    linarith only [sq_nonneg (R-X),sq_nonneg (R+0.005*n),
      sq_nonneg (X-0.005*n),sq_nonneg n,sq_nonneg R,sq_nonneg X]
  linarith only [mul_nonneg hn flat,mul_le_mul_of_nonneg_left p (sq_nonneg R),
    mul_le_mul_of_nonneg_left q (sq_nonneg X)]

theorem exterior_cubic {n r x : ℝ} (hn : 0 ≤ n) (hx : 0 ≤ x) (h : 2*r+x ≤ 1.6*n) :
    0 ≤ 42*(2.5*(1.6*n-r)+5*x)*(0.0131*n^2+(r-0.65*n)^2) +
      x*(42*(-0.4*n+0.5*r+1.5*x)^2 +
        84*((n-r)/2)*(1.2*n-0.5*r+0.5*x) - 231*((n-r)/2)^2 -
        (-4.1*n+2*r+6*x)^2 - 21*r^2 - 42*((1.6*n-r-x)/2)^2) := by
  have cert := exterior_shifted (R := r-0.658*n) (X := x-0.141*n) hn
    (by linarith only [h,hx]) (by linarith only [hx])
  linarith only [cert]

theorem exterior_square {n r x u A : ℝ}
    (pos : 0 ≤ -0.4*n+0.5*r+1.5*x + 4*((n-r)/2-u))
    (lower : -0.4*n+0.5*r+1.5*x + 4*((n-r)/2-u) ≤ A) :
    42*(-0.4*n+0.5*r+1.5*x)^2 +
      84*((n-r)/2)*(1.2*n-0.5*r+0.5*x) - 231*((n-r)/2)^2 -
      (-4.1*n+2*r+6*x)^2 ≤
    42*(A^2 + 2*u*(1.2*n-0.5*r+0.5*x) - 5.5*u^2 -
      (2.5*(1.6*n-r)+5*x)*((n-r)/2-u)) := by
  have bound := pow_le_pow_left₀ pos lower 2
  linarith only [bound,sq_nonneg (21*((n-r)/2-u)+(-4.1*n+2*r+6*x))]

theorem exterior_small {n r x u : ℝ} (hx : 0 ≤ x)
    (small : -0.4*n+0.5*r+1.5*x + 4*((n-r)/2-u) ≤ 0) :
    ((n-r)/2-u)*x ≤ 0.0131*n^2+(r-0.65*n)^2 := by
  linarith only [mul_nonpos_of_nonneg_of_nonpos hx small,sq_nonneg n,
    sq_nonneg (x-0.075*n),sq_nonneg (x+0.5*(r-0.65*n)),sq_nonneg (r-0.65*n),sq_nonneg x]

end Erdos917
