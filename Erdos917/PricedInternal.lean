import Erdos917.WeightedArcs
import Erdos917.Triangle758

/-!
# A sharper internal edge estimate from a uniform triangle gap

The third-order price is supplied by the four-clique bound at
the common neighbor. The estimate also covers nonpositive gaps.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {F G : SimpleGraph V} {W : Finset V}
    {b : V} {a e c g k n r : ℝ}

theorem price_comparison (hk : 8 ≤ k) (hg : 0 ≤ g) (size : g ≤ c)
    (ac : a ≤ c) (ae : a ≤ e) (fee : r = a+0.758*n-2*c-e)
    (relevant : -g ≤ 2*k*r) :
    g ≤ k*(0.842*n-c-a) := by
  have pos : 0 < 2*k := by linarith only [hk]
  have neg : -g/16 ≤ r := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [relevant,mul_le_mul_of_nonneg_right hk hg]
  have room : g ≤ 8*(0.842*n-c-a) := by
    linarith only [hg,size,ac,ae,fee,neg]
  have extra : 0 ≤ 0.842*n-c-a := by linarith only [room,hg]
  exact room.trans (mul_le_mul_of_nonneg_right hk extra)

set_option maxHeartbeats 950000 in
theorem priced_internal (crit : EdgeCritical G 5) (scr : Screened G F)
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2)
    (minimum : ∀ v, a ≤ cost F 4 v) (floor : ∀ v ∈ W, c ≤ cost F 4 v)
    (ac : a ≤ c) (size : (W.card : ℝ) ≤ c) (adj : ∀ v ∈ W, F.Adj b v)
    (hk : 8 ≤ k) :
    let T := a+0.758*(Fintype.card V+2)-2*c-cost F 4 b
    2*internalArcs F W ≤ 4*k*extraCost F W c+((W.card : ℝ)-k*T)^2 := by
  intro T
  have pos : 0 ≤ k := by linarith only [hk]
  have non (x) (hx : x ∈ W) : 0 ≤ cost F 4 x-c := sub_nonneg.mpr (floor x hx)
  have hg : 0 ≤ (W.card : ℝ) := Nat.cast_nonneg _
  rcases le_total (-(W.card : ℝ)) (2*k*T) with rel | neg
  · have space := price_comparison hk hg size ac (minimum b) (r := T)
      (n := Fintype.card V+2) rfl rel
    apply neighborhood_charge crit scr.toCoupled scr.le adj non pos
    · intro x hx y hy xy
      have h : AnchorTriple F b x y := ⟨adj x hx,adj y hy,xy⟩
      unfold T
      linarith only [h.cost_gap_758 crit scr low minimum]
    intro x hx y hy z hz xy xz yz
    have h : AnchorTriple F b x y := ⟨adj x hx,adj y hy,xy⟩
    have pay := h.shifted_cost_16 crit scr.narrow scr.le (adj z hz) xz yz
    unfold T
    linarith only [space,mul_le_mul_of_nonneg_left pay pos]
  have cheap : internalArcs F W ≤ (W.card : ℝ)^2 :=
    sub_le_self _ (Nat.cast_nonneg _)
  have goal : 3*(W.card : ℝ) ≤ 2*(W.card-k*T) := by linarith only [neg]
  have sq := pow_le_pow_left₀ (by positivity) goal 2
  have cash : 0 ≤ extraCost F W c := sum_nonneg non
  linarith only [cheap,sq,sq_nonneg (W.card : ℝ),mul_nonneg pos cash]

end Erdos917