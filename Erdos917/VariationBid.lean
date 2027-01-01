import Erdos917.VariationCompare

/-!
# Separate utility costs of a positive and a negative change
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge Real

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {x y z : V}
  {S U W X Y : Finset V} {w g : V → ℝ} {a b r q : ℝ}

def bid (r : ℝ) (X Y : Finset V) (w : V → ℝ) (v : V) :=
  if v ∈ X then r*w v else if v ∈ Y then -w v else 0

omit [Fintype V] in
theorem bid_feasible (hr : 1 ≤ r) (hn : ∀ v, 0 ≤ w v)
    (hc : ∀ v, (1+r)*w v ≤ 1) (X Y : Finset V) :
    Feasible r (X ∪ Y) w (bid r X Y w) := by
  refine ⟨hr,hn,hc,?_,?_,?_⟩
  · intro x
    unfold bid
    split_ifs <;> linarith only [hn x,mul_le_mul_of_nonneg_right hr (hn x)]
  · intro x
    unfold bid
    split_ifs <;> linarith only [hn x,mul_le_mul_of_nonneg_right hr (hn x)]
  intro x h
  simp only [mem_union,not_or] at h
  simp [bid,h.1,h.2]

theorem utility_transfer {v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hv : 0 ≤ v) :
    (1+r)*(utility a b v-log (1+r)/b*v) ≤ utility a b (v+r*v) := by
  have h := utility_scale ha hb hr hv (show 0 ≤ v+r*v by positivity)
    (le_of_eq (by ring))
  convert h using 1
  unfold utility
  ring

omit [Fintype V] in
theorem bid_vertex (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hn : 0 ≤ w x) (dis : Disjoint X Y) :
    (1+r)*(utility a b (w x)
      -log (1+r)/b*(if x ∈ X then w x else 0)
      -log (1+1/r)/b*(if x ∈ Y then w x else 0)) ≤
      utility a b (up w (bid r X Y w) x)+r*utility a b (down r w (bid r X Y w) x) := by
  by_cases hx : x ∈ X
  · have hy := disjoint_left.mp dis hx
    rw [show down r w (bid r X Y w) x = 0 by simp [down,bid,hx,hr.ne']]
    simpa [up,bid,hx,hy,utility_zero] using utility_transfer ha hb hr hn
  by_cases hy : x ∈ Y
  · have h := mul_le_mul_of_nonneg_left
      (utility_transfer ha hb (one_div_pos.mpr hr) hn) hr.le
    rw [← mul_assoc,show r*(1+1/r)=1+r by field_simp; ring] at h
    rw [show down r w (bid r X Y w) x = w x + 1/r*w x by
      simp [down,bid,hx,hy,div_eq_mul_inv,mul_comm]]
    simpa [up,bid,hx,hy,utility_zero] using h
  simp [up,down,bid,hx,hy]
  exact le_of_eq (by ring)

theorem bid_income (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hn : ∀ x, 0 ≤ w x) (dis : Disjoint X Y) :
    (1+r)*((∑ x, utility a b (w x))
      -log (1+r)/b*(∑ x ∈ X, w x)-log (1+1/r)/b*(∑ x ∈ Y, w x)) ≤
      (∑ x, utility a b (up w (bid r X Y w) x))+
        r*∑ x, utility a b (down r w (bid r X Y w) x) := by
  have h := sum_le_sum (s:=univ) fun x _ => bid_vertex ha hb hr (hn x) dis
  rw [← mul_sum,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
    ← sum_filter,← sum_filter,sum_add_distrib,← mul_sum] at h
  simpa using h

end

end Erdos917.Variation
