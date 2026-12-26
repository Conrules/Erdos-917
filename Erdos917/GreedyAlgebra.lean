import Erdos917.GreedyCubic

/-!
# Scalar form of the greedy triangle argument

The large third-cost case uses only the nested minimum degrees.
Otherwise the four-clique estimate controls the loss from internal
edges on the three shores.
-/

namespace Erdos917

theorem greedy_base {n a b d : ℝ} (r : a+b ≤ n)
    (non : 1.6*n - (a+b) - 2*d ≤ 0) :
    0.36298*n^2 ≤ a^2+b^2+(n-a-b)*d := by
  linarith only [sq_nonneg n,sq_nonneg (a-b),sq_nonneg (a+b-0.65*n),
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr r) non]

theorem greedy_bound {n a b d u A δ M : ℝ} (hn : 0 < n) (ha : 0 ≤ a)
    (hab : a ≤ b) (hbd : b ≤ d) (small : a+b < n)
    (base : a^2+b^2+(n-a-b)*d ≤ M)
    (strong : a^2+b^2+(n-a-b)*d + u*(1.6*n-(a+b)-2*d) + δ ≤ M)
    (pos : 0 ≤ A) (lower : 4*n - 3*(a+b+d) - 4*u ≤ A)
    (key : 0 < 1.6*n-(a+b)-2*d →
      (1.6*n-(a+b)-2*d) * (A*(A+2*u)-(a^2+b^2+d^2)) ≤ 4*(1.6*n-(a+b))*δ) :
    0.36298*n^2 ≤ M := by
  rcases le_or_gt (1.6*n-(a+b)-2*d) 0 with neg | hx
  · exact (greedy_base small.le neg).trans base
  have tau : 0 < 1.6*n-(a+b) := by linarith only [hn,small]
  have cert := greedy_cubic hn.le (add_nonneg ha (ha.trans hab)) hx.le
    (by linarith only [hab,hbd])
  have elim := greedy_square (u := u) (x := 1.6*n-(a+b)-2*d) tau.le pos
    (by linarith only [lower])
  have gap : 0 ≤ 4*(1.6*n-(a+b))-(1.6*n-(a+b)-2*d) := by
    linarith only [tau,ha,hab,hbd]
  apply le_of_mul_le_mul_left _ tau
  linarith only [cert,mul_le_mul_of_nonneg_left elim hx.le,
    mul_nonneg gap (sq_nonneg (a-b)),mul_le_mul_of_nonneg_left strong tau.le,key hx]

end Erdos917
