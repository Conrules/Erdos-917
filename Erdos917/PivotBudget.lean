import Erdos917.PivotReserve

/-!
# Eliminating the gap between the selected endpoint and a cheapest neighbor
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {F : SimpleGraph V} {a b c x y p : V} {t : ℝ}

theorem Pivot.weighted (h : Pivot F a b c) (g : PivotGap F a b p t)
    {q : ℝ} (pos : 0 ≤ q) :
    pivotMass F a b c (absent F a) + (1-q)*pivotMass F a b c (outNbr F a) +
      4*(cost F 4 b-cost F 4 a) + 3*(cost F 4 c-cost F 4 b) +
      (q*(Fintype.card V-cost F 4 a-cost F 4 b+8+t)-(singleView F a b c).card)*t ≤
        greedyFree F a b c := by
  linarith only [mul_le_mul_of_nonneg_left (h.reserve_weak g) pos,
    h.account g,pivotMass_split F a b c]

theorem Pivot.retain (h : Pivot F a b c) {q : ℝ} (pos : 0 ≤ q)
    (ok : ((singleView F a b c).card : ℝ) ≤ q*(Fintype.card V-cost F 4 a-cost F 4 b+8)) :
    pivotMass F a b c (absent F a) + (1-q)*pivotMass F a b c (outNbr F a) +
      4*(cost F 4 b-cost F 4 a) + 3*(cost F 4 c-cost F 4 b) ≤ greedyFree F a b c := by
  obtain ⟨p,t,g⟩ := h.gap
  have big := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (a:=(Fintype.card V : ℝ)-cost F 4 a-cost F 4 b+8) g.nonneg) pos
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (ok.trans big))
    g.nonneg)) (h.weighted g pos)

theorem Pivot.square (h : Pivot F a b c) {q : ℝ} (pos : 0 ≤ q) :
    4*q*(pivotMass F a b c (absent F a) + (1-q)*pivotMass F a b c (outNbr F a) +
      4*(cost F 4 b-cost F 4 a) + 3*(cost F 4 c-cost F 4 b) - greedyFree F a b c) ≤
    (max (((singleView F a b c).card : ℝ) -
      q*(Fintype.card V-cost F 4 a-cost F 4 b+8)) 0)^2 := by
  obtain ⟨p,t,g⟩ := h.gap
  let w := ((singleView F a b c).card : ℝ) - q*(Fintype.card V-cost F 4 a-cost F 4 b+8)
  have cut := mul_le_mul_of_nonneg_right (le_max_left w 0) g.nonneg
  have non : 0 ≤ 4*q := by positivity
  have bill := h.weighted g pos
  have sq := sq_nonneg (max w 0 - 2*q*t)
  unfold w at cut sq
  linarith only [mul_le_mul_of_nonneg_left bill non,mul_le_mul_of_nonneg_left cut non,sq]


end Erdos917
