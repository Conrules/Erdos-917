import Erdos917.ShiftProduct

/-!
# A scalar estimate for changing the third anchor

The product of two nonnegative rank estimates controls their
joint deficit from two prescribed values. No positivity of the
prescribed values is needed.
-/

namespace Erdos917

variable {x y a b r M t d : ℝ}

theorem rank_defect (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : a-r ≤ x) (hb : b-r ≤ y)
    (prod : x*y ≤ M) (pos : 0 ≤ a+b-2*r) :
    (a+b-2*r)^2 ≤ (a-b)^2+4*M := by
  have non : 0 ≤ M := (mul_nonneg hx hy).trans prod
  have cross : (a-r)*(b-r) ≤ M := by
    rcases le_total 0 (a-r) with left | left
    · rcases le_total 0 (b-r) with right | right
      · exact (mul_le_mul ha hb right hx).trans prod
      exact (mul_nonpos_of_nonneg_of_nonpos left right).trans non
    exact (mul_nonpos_of_nonpos_of_nonneg left (by linarith only [left,pos])).trans non
  linarith only [cross]

theorem rank_tangent (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : a-r ≤ x) (hb : b-r ≤ y)
    (prod : x*y ≤ M) (ht : 0 ≤ t) (hd : 0 ≤ d) :
    2*t*d*(a+b-2*r) ≤ t^2*((a-b)^2+4*M)+d^2 := by
  rcases le_total 0 (a+b-2*r) with pos | neg
  · linarith only [mul_le_mul_of_nonneg_left (rank_defect hx hy ha hb prod pos) (sq_nonneg t),
      sq_nonneg (t*(a+b-2*r)-d)]
  have non : 0 ≤ M := (mul_nonneg hx hy).trans prod
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) neg).trans (by positivity)

end Erdos917