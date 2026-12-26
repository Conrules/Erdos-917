import Erdos917.ExteriorCubic

/-!
# Scalar bound including private witnesses outside the shores
-/

namespace Erdos917

theorem exterior_bound {n a b d u A δ M : ℝ} (hn : 0 < n) (ha : 0 ≤ a)
    (hab : a ≤ b) (hbd : b ≤ d) (small : a+b < n)
    (base : a^2+b^2+(n-a-b)*d ≤ M)
    (strong : a^2+b^2+(n-a-b)*d + u*(1.6*n-(a+b)-2*d) + δ ≤ M)
    (pos : 0 ≤ δ) (lower : 4*n - 3*(a+b+d) - 4*u ≤ A)
    (key : 0 < 1.6*n-(a+b)-2*d →
      (1.6*n-(a+b)-2*d) * (A^2 + 2*u*(2*n-(a+b+d)) - 5.5*u^2 - (a^2+b^2+d^2)) ≤
        (4*d+6*(1.6*n-(a+b)-2*d))*δ) :
    0.3644*n^2 ≤ M := by
  let x := 1.6*n-(a+b)-2*d
  rcases le_or_gt x 0 with neg | hx
  · unfold x at neg
    linarith only [base,sq_nonneg n,sq_nonneg (a-b),sq_nonneg (a+b-0.65*n),
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr small.le) neg]
  let K := 2.5*(1.6*n-(a+b))+5*x
  have kp : 0 < K := by unfold K; linarith only [hn,small,hx]
  have bud : 4*d+6*x ≤ K := by
    unfold K
    unfold x at hx ⊢
    linarith only [ha,hab,hbd,hx]
  have big : 0 ≤ K-x := by unfold K; linarith only [hn,small,hx]
  have low : -0.4*n+0.5*(a+b)+1.5*x + 4*((n-(a+b))/2-u) ≤ A := by
    unfold x
    linarith only [lower]
  rcases le_or_gt (-0.4*n+0.5*(a+b)+1.5*x + 4*((n-(a+b))/2-u)) 0 with neg | high
  · have low' := exterior_small hx.le neg
    unfold x at low'
    linarith only [low',strong,pos,sq_nonneg (a-b)]
  have cert := exterior_cubic hn.le hx.le (r := a+b)
    (by unfold x; linarith only [hab,hbd])
  have elim := mul_le_mul_of_nonneg_left (exterior_square high.le low) hx.le
  have pay := (key hx).trans (mul_le_mul_of_nonneg_right bud pos)
  have compare := mul_nonneg big (sq_nonneg (a-b))
  have total := mul_le_mul_of_nonneg_left strong kp.le
  apply le_of_mul_le_mul_left _ kp
  unfold K at pay compare total ⊢
  unfold x at cert elim pay compare total ⊢
  linarith only [cert,elim,pay,compare,total]

end Erdos917
