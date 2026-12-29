import Erdos917.RankSum

/-!
# Quadratic estimates for average deficits, including the empty class
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

/-- The variables p, b and e are row averages when the third class is nonempty.
The fourth variable is an average size of a minimum vertex cover. -/
structure RankMeans (z g v t U E P M Q A C p b e r : ℝ) : Prop where
  p_non : 0 ≤ p
  b_non : 0 ≤ b
  e_non : 0 ≤ e
  r_non : 0 ≤ r
  b_le : b ≤ v
  width : 2*r+p ≤ g
  first : z*p = P
  second : z*b = M
  extra : z*e = E
  price : 2*t*r ≤ 2*U+g*e
  rank : A*C ≤ Q+C*(2*p+r)+2*A*b

variable {z g v t U E P M Q A C R : ℝ}

theorem rank_means_exists (zn : 0 ≤ z) (gn : 0 ≤ g) (vn : 0 ≤ v) (un : 0 ≤ U)
    (en : 0 ≤ E) (empty : z = 0 → E = 0) (pn : 0 ≤ P) (mn : 0 ≤ M) (qn : 0 ≤ Q)
    (mb : M ≤ z*v) (ag : A ≤ 2*g) (cn : 0 ≤ C) (rn : 0 ≤ R)
    (size : 2*R+P ≤ z*g) (cost : 2*t*R ≤ 2*z*U+g*E)
    (rank : z*(A*C) ≤ z*Q+C*(2*P+R)+2*A*M) :
    ∃ p b e r, RankMeans z g v t U E P M Q A C p b e r := by
  rcases zn.eq_or_lt with eq|hz
  · subst z
    refine ⟨g,0,0,0,gn,le_rfl,le_rfl,le_rfl,vn,by simp,?_,?_,?_,?_,?_⟩
    · linarith only [pn,rn,size]
    · linarith only [mn,mb]
    · rw [zero_mul,empty rfl]
    · linarith only [un]
    linarith only [qn,mul_le_mul_of_nonneg_right ag cn]
  refine ⟨P/z,M/z,E/z,R/z,div_nonneg pn hz.le,div_nonneg mn hz.le,div_nonneg en hz.le,
    div_nonneg rn hz.le,(div_le_iff₀ hz).mpr (by rw [mul_comm]; exact mb),?_,
    mul_div_cancel₀ _ hz.ne',mul_div_cancel₀ _ hz.ne',mul_div_cancel₀ _ hz.ne',?_,?_⟩
  · rw [← mul_div_assoc,← add_div,div_le_iff₀ hz,mul_comm g]
    exact size
  · apply le_of_mul_le_mul_left _ hz
    rw [mul_add,mul_left_comm z g,mul_div_cancel₀ _ hz.ne',mul_left_comm z (2*t),
      mul_div_cancel₀ _ hz.ne']
    linarith only [cost]
  apply le_of_mul_le_mul_left _ hz
  rw [mul_add,mul_add,mul_left_comm z C,mul_add z (2*(P/z)),mul_left_comm z 2,
    mul_div_cancel₀ _ hz.ne',mul_div_cancel₀ _ hz.ne',
    mul_left_comm z (2*A),mul_div_cancel₀ _ hz.ne']
  exact rank

theorem RankMeans.mono {p b e r U' : ℝ} (h : RankMeans z g v t U E P M Q A C p b e r)
    (up : U ≤ U') : RankMeans z g v t U' E P M Q A C p b e r :=
  { h with price := h.price.trans (by linarith only [up]) }

end Erdos917
