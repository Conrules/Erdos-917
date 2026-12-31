import Erdos917.AbsentFour

/-!
# A family of quadratic inequalities for the cost of a four-clique
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y z : V} {P S T : ℝ}
    {N r : ℝ}

theorem absent_product_tangent (pos : 0 ≤ 2*N-3*P+10*r) :
    (2*N-3*P+10*r)*(5*N-3*S) ≤
      3*(max (5*N-3*S) 0 * max (9*N-5*S-P) 0)+5*r^2 := by
  rcases le_total (5*N-3*S) 0 with l|l
  · exact (mul_nonpos_of_nonneg_of_nonpos pos l).trans (by positivity)
  rw [max_eq_left l]
  linarith only [sq_nonneg (5*N-3*S-r),
    mul_le_mul_of_nonneg_left (le_max_left (9*N-5*S-P) 0) l]

theorem AnchorTriple.absent_tangent (h : AnchorTriple F a x y)
    (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (floor : ∀ w ∈ absent F a, P ≤ cost F 4 w) (hz : z ∈ common3 F a x y)
    (pos : 0 ≤ 2*((Fintype.card V : ℝ)+2)-3*P+10*r) :
    (2*((Fintype.card V : ℝ)+2)-3*P+10*r)*
      (5*((Fintype.card V : ℝ)+2)-3*(cost F 4 a+cost F 4 x+cost F 4 y+cost F 4 z)) ≤
      3*extraCost F (absent F a) P + 5*r^2 := by
  exact (absent_product_tangent pos).trans (add_le_add
    (mul_le_mul_of_nonneg_left (h.absent_charge crit pair le floor hz le_rfl) (by norm_num)) le_rfl)

theorem AnchorTriple.absent_floor (h : AnchorTriple F a x y)
    (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (floor : ∀ w ∈ absent F a, P ≤ cost F 4 w) (hz : z ∈ common3 F a x y)
    (pos : 0 < 2*((Fintype.card V : ℝ)+2)-3*P+10*r)
    (bill : 3*extraCost F (absent F a) P + 5*r^2 ≤
      (2*((Fintype.card V : ℝ)+2)-3*P+10*r)*(5*((Fintype.card V : ℝ)+2)-3*S)) :
    S ≤ cost F 4 a+cost F 4 x+cost F 4 y+cost F 4 z := by
  have lhs := h.absent_tangent crit pair le floor hz pos.le
  have sign := le_of_mul_le_mul_left (lhs.trans bill) pos
  linarith only [sign]


end Erdos917
