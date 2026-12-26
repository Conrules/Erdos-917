import Erdos917.Select
import Erdos917.Tangent

/-!
# Choosing a triangle of low total cost

All choices are made in the same graph. The third vertex is not
required to have low row loss.
-/

namespace Erdos917
open SimpleGraph Finset

variable {V : Type*} [Fintype V] {F : SimpleGraph V} {a b : V}

def LowTotal (F : SimpleGraph V) : Prop :=
  (∑ x, anchorScore F x) ≤ 0.0023 * scaleN V ^ 3

structure LightPair (F : SimpleGraph V) (a b : V) : Prop where
  adj : F.Adj a b
  first : anchorScore F a ≤ 0.00231 * scaleN V ^ 2
  second : anchorScore F b ≤ 0.00435 * scaleN V ^ 2
  shared : (overlap F a b : ℝ) ≤ 0.02175 * scaleN V

theorem LowTotal.first (h : LowTotal F) (big : 10000 ≤ scaleN V) :
    ∃ a, anchorScore F a ≤ 0.00231 * scaleN V ^ 2 := by
  have n : 0 < ((univ : Finset V).card : ℝ) := by
    rw [card_univ]
    unfold scaleN at big
    linarith
  have rel : 0.0023 * scaleN V ≤ 0.00231 * (Fintype.card V : ℝ) := by
    unfold scaleN at *
    linarith
  have le : (∑ x, anchorScore F x) ≤
      (univ : Finset V).card * (0.00231 * scaleN V ^ 2) := by
    rw [card_univ]
    exact h.trans (by linarith only [mul_le_mul_of_nonneg_right rel (sq_nonneg (scaleN V))])
  obtain ⟨x,_,small⟩ := choose_below n le
  exact ⟨x,small⟩

theorem LowTotal.pair (h : LowTotal F) (big : 10000 ≤ scaleN V) :
    ∃ a b, LightPair F a b := by
  obtain ⟨x,small⟩ := h.first big
  have pos := scaleN_pos V
  have high := (first_cost F x small).2
  have row := (row_le_score F x).trans small
  have budget : (∑ y, anchorScore F y) + 0.20 * scaleN V * rowLoss F x ≤
      (scaleN V - cost F 2 x) * (0.00435 * scaleN V ^ 2) := by
    unfold LowTotal at h
    linarith only [h,mul_le_mul_of_nonneg_left row pos.le,
      mul_le_mul_of_nonneg_right high (sq_nonneg (scaleN V)),pow_pos pos 3]
  obtain ⟨y,adj,ok⟩ := pick_neighbor F x (by linarith) budget
  have no : 0 ≤ 0.20 * scaleN V * overlap F x y := by positivity
  refine ⟨x,y,adj,small,by linarith only [ok,no],?_⟩
  apply le_of_mul_le_mul_left _ pos
  linarith only [ok,score_nonneg F y]

theorem LightPair.third (pair : LightPair F a b) (h : LowTotal F) :
    ∃ z, F.Adj a z ∧ F.Adj b z ∧
      ((overlap F a z : ℝ) + overlap F b z ≤ 0.027 * scaleN V) ∧
      0.216 * scaleN V + 2 * ((overlap F a z : ℝ) + overlap F b z) ≤ cost F 2 z := by
  have pos := scaleN_pos V
  have ha := (first_cost F a pair.first).2
  have hb := (second_cost F b pair.second).2
  have ra := (row_le_score F a).trans pair.first
  have rb := (row_le_score F b).trans pair.second
  have room : 0.275 * scaleN V ≤ scaleN V - cost F 2 a - cost F 2 b := by linarith
  have budget : scaleN V * ((rowLoss F a : ℝ) + rowLoss F b) +
      0.25 * (∑ y, anchorScore F y) ≤
      (scaleN V - cost F 2 a - cost F 2 b) * (0.027 * scaleN V ^ 2) := by
    unfold LowTotal at h
    linarith only [h,mul_le_mul_of_nonneg_left ra pos.le,
      mul_le_mul_of_nonneg_left rb pos.le,pow_pos pos 3,
      mul_le_mul_of_nonneg_right room (sq_nonneg (scaleN V))]
  obtain ⟨z,az,bz,ok⟩ := pick_common F a b pos.le (by norm_num) (by positivity)
    (by linarith) budget
  refine ⟨z,az,bz,?_,?_⟩
  · apply le_of_mul_le_mul_left _ pos
    linarith only [ok,score_nonneg F z]
  · apply le_of_mul_le_mul_left _ pos
    linarith only [ok,last_cost F z]

end Erdos917
