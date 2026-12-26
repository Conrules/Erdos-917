import Erdos917.ExteriorCubic

/-!
# Cubic certificate with the corrected common neighborhood

The new four-clique estimate applies to the common neighborhood.
Internal edges may use the earlier four-clique estimate. The
substitution in W diagonalizes all third-order mixed terms.
-/

namespace Erdos917

private theorem centered_cost {n R X W : ℝ} (hn : 0 ≤ n)
    (hr : R ≤ 0.16*n) (hx : -0.06*n ≤ X) :
    0 ≤ 0.4897676*n^3 + 2.142*n^2*R + 4.4086*n^2*X - 1.4406*n^2*W -
      1524*n*R*X - 1008*n*R*W - 8782.2*n*X*W +
      R^2*(15729.12*n-15120*R+19440*X) + X^2*(11753.7*n+6300*X) +
      W^2*(8440.74*n+79380*X) := by
  have p : 12000*n ≤ 15729.12*n-15120*R+19440*X := by linarith only [hr,hx,hn]
  have q : 11000*n ≤ 11753.7*n+6300*X := by linarith only [hx,hn]
  have r : 3600*n ≤ 8440.74*n+79380*X := by linarith only [hx,hn]
  have flat : 0 ≤ 0.4897676*n^2 + 2.142*n*R + 4.4086*n*X - 1.4406*n*W -
      1524*R*X - 1008*R*W - 8782.2*X*W + 12000*R^2 + 11000*X^2 + 3600*W^2 := by
    linarith only [sq_nonneg (R-X),sq_nonneg (R-W),sq_nonneg (2*X-W),
      sq_nonneg (R+0.01*n),sq_nonneg (X+0.01*n),sq_nonneg (W-0.01*n),
      sq_nonneg n,sq_nonneg R,sq_nonneg X,sq_nonneg W]
  linarith only [mul_nonneg hn flat,mul_le_mul_of_nonneg_left p (sq_nonneg R),
    mul_le_mul_of_nonneg_left q (sq_nonneg X),mul_le_mul_of_nonneg_left r (sq_nonneg W)]

theorem coupled_cubic {n r d u : ℝ} (hn : 0 ≤ n) (ordered : r ≤ 2*d)
    (large : 0.113*n ≤ (5/3)*n-r-2*d) :
    0 ≤ (4*d+6*(1.6*n-r-2*d)) *
      (r^2/2+(n-r)*d+u*((5/3)*n-r-2*d)-0.3682*n^2) +
      (1.6*n-r-2*d) * ((4*n-3*(r+d)-4*u)^2 + 2*u*(2*n-r-d) -
        5.5*u^2 - r^2/2-d^2) := by
  let R := r-0.675*n
  let X := (5/3)*n-r-2*d-0.173*n
  let W := u-0.021*n+3*R/7-X/3
  have cert := centered_cost (R := R) (X := X) (W := W) hn
    (by unfold R; linarith only [ordered,large,hn]) (by unfold X; linarith only [large])
  unfold W X R at cert
  linarith only [cert]

end Erdos917
