import Erdos917.VariationBid

/-!
# The exact change of edge costs between two sets
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge Real

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {x y z : V}
  {S U W X Y : Finset V} {w g : V → ℝ} {a b r q : ℝ}

def blockCost (F : Network V I) (d : Rates) (w : V → ℝ) (X Y : Finset V) : ℝ :=
  ∑ x ∈ X, ∑ y ∈ Y, F.unitCost d x y * (w x*w y)

omit [Fintype V] in
theorem block_comm (F : Network V I) (d : Rates) (w : V → ℝ) (X Y : Finset V) :
    blockCost F d w X Y = blockCost F d w Y X := by
  unfold blockCost
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [cost_sym F d x y,mul_comm (w x)]

theorem block_sum (F : Network V I) (d : Rates) (w : V → ℝ) (X Y : Finset V) :
    blockCost F d w X Y =
      ∑ x, ∑ y, F.unitCost d x y *
        ((if x ∈ X then w x else 0)*(if y ∈ Y then w y else 0)) := by
  have h (x : V) :
      (∑ y, F.unitCost d x y *
          ((if x ∈ X then w x else 0)*(if y ∈ Y then w y else 0))) =
      if x ∈ X then ∑ y ∈ Y, F.unitCost d x y * (w x*w y) else 0 := by
    by_cases ex : x ∈ X
    · simp only [if_pos ex,mul_ite,mul_zero,← sum_filter]
      simp
    simp [ex]
  simp_rw [h]
  rw [← sum_filter]
  simp [blockCost]

omit [Fintype V] in
theorem bid_value (r : ℝ) (w : V → ℝ) (dis : Disjoint X Y) (x : V) :
    bid r X Y w x = r*(if x ∈ X then w x else 0) - (if x ∈ Y then w x else 0) := by
  by_cases hx : x ∈ X
  · simp [bid,hx,disjoint_left.mp dis hx]
  simp only [bid,if_neg hx,mul_zero]
  split <;> ring

theorem bid_cost (F : Network V I) (d : Rates) (w : V → ℝ) (r : ℝ)
    (dis : Disjoint X Y) :
    F.penalty d (bid r X Y w) =
      r^2*blockCost F d w X X + blockCost F d w Y Y - 2*r*blockCost F d w X Y := by
  calc
    _ = r^2*blockCost F d w X X + blockCost F d w Y Y -
          r*blockCost F d w X Y - r*blockCost F d w Y X := by
      simp only [block_sum,Network.penalty,mul_sum,← sum_add_distrib,← sum_sub_distrib]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      rw [bid_value r w dis,bid_value r w dis]
      ring
    _ = _ := by rw [block_comm F d w Y X]; ring

end

end Erdos917.Variation
