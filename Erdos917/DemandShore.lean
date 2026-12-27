import Erdos917.DemandBatch

/-!
# A quadratic bound from private witnesses of the third shore
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

theorem witness_price_tangent {r h d U k l : ℝ} (non : 0 ≤ U)
    (price : 0 ≤ r → 4*r*h ≤ 4*U+3*(r-d)^2)
    (hk : 0 ≤ k) (hl : 0 ≤ l) :
    0 ≤ k*(4*U+3*(r-d)^2-4*r*h)+(l-k*r-h)^2 := by
  rcases le_total 0 r with pos | neg
  · exact add_nonneg (mul_nonneg hk (sub_nonneg.mpr (price pos))) (sq_nonneg _)
  have pay : 0 ≤ k*(4*U+3*(r-d)^2) := by positivity
  have knr := mul_nonpos_of_nonneg_of_nonpos hk neg
  rcases le_total 0 h with big | small
  · linarith only [pay,mul_nonpos_of_nonpos_of_nonneg knr big,sq_nonneg (l-k*r-h)]
  linarith only [pay,sq_nonneg (k*r-h),sq_nonneg l,
    mul_nonpos_of_nonneg_of_nonpos hl (add_nonpos knr small)]

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {τ : ℕ}
    {a b c : V} {m i q : ℕ} {u H : ℝ}

theorem ShoreData.demand_bound (s : ShoreData G F c (shore F c a b) m i q)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (pair : Coupled G F)
    (le : F ≤ G) (rate : TriangleRate F τ) (lim : τ ≤ 800)
    (minimum : ∀ x, u ≤ cost F 4 x)
    (floor : ∀ x ∈ shore F a b c, cost F 4 a ≤ cost F 4 x)
    (other : ∀ x ∈ singleView F b c a, cost F 4 a ≤ cost F 4 x)
    (budget : extraCost F (singleView F b c a) (cost F 4 a) ≤ H) :
    let h := ((shore F c a b).card : ℝ)-q-m-(overlap F b c+5 : ℝ)
    let d := (m : ℝ)+(overlap F b c+5 : ℝ)-(overlap F a b+5 : ℝ)
    let r := u+(τ : ℝ)/1000*(Fintype.card V+2)-2*cost F 4 a-cost F 4 b
    let U := extraCost F (shore F a b c) (cost F 4 a)+H
    ∀ k l w : ℝ, 0 ≤ k → 0 ≤ l → w ≤ d →
      0 ≤ k*(4*U+3*(r-w)^2-4*r*h)+(l-k*r-h)^2 := by
  intro h d r U k l w hk hl hw
  let A := shore F a b c
  let X := singleView F b c a
  let W := A ∪ X
  have lower (x) (hx : x ∈ W) : cost F 4 a ≤ cost F 4 x :=
    (mem_union.mp hx).elim (floor x) (other x)
  have common (x) (hx : x ∈ W) : F.Adj b x := by
    rcases mem_union.mp hx with ha | hx
    · exact ((mem_shore F).mp ha).2.2.1
    exact (mem_singleView.mp hx).1
  have dis : Disjoint A X := by
    simp only [A,X,Finset.disjoint_left,mem_shore,mem_singleView]
    tauto
  have fee : extraCost F W (cost F 4 a) ≤ U := by
    unfold W U extraCost
    rw [sum_union dis]
    exact add_le_add le_rfl budget
  have non : 0 ≤ extraCost F W (cost F 4 a) :=
    sum_nonneg fun x hx => sub_nonneg.mpr (lower x hx)
  refine witness_price_tangent (non.trans fee) ?_ hk hl
  intro pos
  obtain ⟨S,sub,keep,need⟩ := s.witness_demands le t
  have val := rate.prices lim crit pair le minimum (minimum a) lower common
    (show r ≤ _ from le_rfl)
  have bill := Demand.triple_demand val pos sub need keep
    (show h+w ≤ h+d from add_le_add le_rfl hw)
  exact bill.trans (add_le_add (mul_le_mul_of_nonneg_left fee (by norm_num)) le_rfl)

end Erdos917
