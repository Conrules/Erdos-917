import Erdos917.PairSum

/-!
# A cubic certificate for three greedy anchors

Here n is the order, r the sum of the first two shifted missing
degrees and x the excess forced by a four-clique over twice the
third shifted missing degree. All decimals are rational numbers.
-/

namespace Erdos917

private theorem shifted_cubic {n R X : ℝ} (hn : 0 ≤ n)
    (hr : R ≤ 0.146*n) (hx : X ≤ 1.442*n) (h : 2*R+X ≤ 0.134*n) :
    0 ≤ 0.000002528*n^3 + 0.000331*n^2*R - 0.000275*n^2*X - 0.167125*n*R*X +
      R^2*(3.5495625*n-4*R-1.28125*X) + X^2*(2.1175625*n-2.1875*R-0.53125*X) := by
  have p : 2*n ≤ 3.5495625*n-4*R-1.28125*X := by linarith only [hn,h,hr]
  have q : 0.1*n ≤ 2.1175625*n-2.1875*R-0.53125*X := by linarith only [hn,hr,hx]
  have flat : 0 ≤ 0.000002528*n^2 + 0.000331*n*R - 0.000275*n*X -
      0.167125*R*X + 2*R^2 + 0.1*X^2 := by
    linarith only [sq_nonneg (R-X),sq_nonneg (R+0.0001655*n),
      sq_nonneg (X-0.01375*n),sq_nonneg n,sq_nonneg R,sq_nonneg X]
  linarith only [mul_nonneg hn flat,mul_le_mul_of_nonneg_left p (sq_nonneg R),
    mul_le_mul_of_nonneg_left q (sq_nonneg X)]

theorem greedy_cubic {n r x : ℝ} (hn : 0 ≤ n) (hr : 0 ≤ r) (hx : 0 ≤ x)
    (h : 2*r+x ≤ 1.6*n) :
    0 ≤ 4*(1.6*n-r)*(0.01452*n^2+(r-0.65*n)^2) +
      x*((-0.4*n+0.5*r+1.5*x)*(0.6*n-0.5*r+1.5*x) -
        (-4.8*n+3*r+9*x)^2/32 - r^2/2 - ((1.6*n-r-x)/2)^2) := by
  have cert := shifted_cubic (R := r-0.654*n) (X := x-0.158*n) hn
    (by linarith) (by linarith) (by linarith)
  linarith only [cert]

/-- Eliminate the triple common neighborhood from the inequality.
No sign is assumed for the affine lower bound on A. -/
theorem greedy_square {n r x u A : ℝ} (tau : 0 ≤ 1.6*n-r) (a : 0 ≤ A)
    (lower : -0.4*n+0.5*r+1.5*x + 4*((n-r)/2-u) ≤ A) :
    (-0.4*n+0.5*r+1.5*x)*(0.6*n-0.5*r+1.5*x) - (-4.8*n+3*r+9*x)^2/32 ≤
      A*(A+2*u) - 4*(1.6*n-r)*((n-r)/2-u) := by
  let y := (A-(-0.4*n+0.5*r+1.5*x))/4
  have wy : (n-r)/2-u ≤ y := by unfold y; linarith only [lower]
  have side : 0.6*n-0.5*r+1.5*x+2*y ≤ A+2*u := by unfold y; linarith only [lower]
  have bound := mul_le_mul_of_nonneg_left wy tau
  have aux := mul_le_mul_of_nonneg_left side a
  have sq := sq_nonneg (y+(-4.8*n+3*r+9*x)/16)
  unfold y at bound aux sq
  linarith only [bound,aux,sq]

end Erdos917
