import Erdos917.Triangle758
import Erdos917.PricedRectangle

/-!
# Charging all ordered edges of a set with a common neighbor

A second nonnegative slope gives a tighter square when k times
the required cost is close to the order of the set.
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {z : V}
    {A : Finset V} {b a k h U T D J x : ℝ}

theorem internal_tangent (hx : 0 ≤ x) (hd : 0 ≤ D) (cap : J ≤ x*x)
    (charge : T*J ≤ 2*x*D) (hk : 0 ≤ k) (hh : 0 ≤ h) :
    0 ≤ 4*h*(2*k*D-J)+((1+h)*x-k*h*T)^2 := by
  have pair : k*T*(x*x-(x*x-J)) ≤ x*(2*k*D) := by
    linarith only [mul_le_mul_of_nonneg_left charge hk]
  rcases edge_minimum hx (by positivity) (sub_nonneg.mpr cap) pair with left | right
  · exact add_nonneg (mul_nonneg (by positivity) (by linarith only [left])) (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left right hh,sq_nonneg ((1-h)*x+k*h*T)]

theorem internal_group (crit : EdgeCritical G 5) (scr : Screened G F)
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2)
    (minimum : ∀ v, a ≤ cost F 4 v) (floor : ∀ v ∈ A, b ≤ cost F 4 v)
    (adj : ∀ v ∈ A, F.Adj z v) (bill : extraCost F A b ≤ U) (hk : 0 ≤ k) (hh : 0 ≤ h) :
    let T := a + 0.758*(Fintype.card V+2)-2*b-cost F 4 z
    0 ≤ 4*h*(2*k*U-internalArcs F A)+((1+h)*A.card-k*h*T)^2 := by
  intro T
  have pay (x) (hx : x ∈ A) (y) (hy : y ∈ A) (xy : F.Adj x y) :
      T ≤ cost F 4 x-b + (cost F 4 y-b) := by
    have triple : AnchorTriple F z x y := ⟨adj x hx,adj y hy,xy⟩
    unfold T
    linarith only [triple.cost_gap_758 crit scr low minimum]
  have non : 0 ≤ extraCost F A b := sum_nonneg fun v hv => sub_nonneg.mpr (floor v hv)
  refine internal_tangent (Nat.cast_nonneg _) (non.trans bill) ?_ ?_ hk hh
  · unfold internalArcs
    rw [sq]
    exact sub_le_self _ (Nat.cast_nonneg _)
  exact (charge_internal F _ _ _ floor pay).trans (mul_le_mul_of_nonneg_left bill (by positivity))

end Erdos917