import Erdos917.VariationBilinear

/-!
# A two-set inequality at the maximizing independent set
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge Real

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {x y z : V}
  {S U W X Y : Finset V} {w g : V → ℝ} {a b r q : ℝ}

theorem two_prices (s : Best F d a U w) (ha : 0 < a) (hr : 1 ≤ r)
    (hc : ∀ v, (1+r)*w v ≤ 1) (dis : Disjoint X Y) :
    2*r*blockCost F d w X Y ≤
      r^2*blockCost F d w X X + blockCost F d w Y Y +
      r*(log (1+r)/d.b*(∑ x ∈ X, w x)+log (1+1/r)/d.b*(∑ x ∈ Y, w x)) := by
  have h := bid_feasible hr s.non hc X Y
  have p := h.pos
  have m := mul_le_mul_of_nonneg_left (s.top _ _ (h.state_up s.toState)) p.le
  have n := mul_le_mul_of_nonneg_left (s.top _ _ (h.state_down s.toState)) (sq_nonneg r)
  have u := mul_le_mul_of_nonneg_left (bid_income ha d.length p s.non dis) p.le
  have z := quadratic F d p w (bid r X Y w)
  rw [bid_cost F d w r dis] at z
  unfold Network.score at m n
  apply le_of_mul_le_mul_left _ (show 0 < 1+r by positivity)
  linarith only [m,n,u,z]

theorem two_charges (s : Best F d a U w) (ha : 0 < a) (hr : 1 ≤ r)
    (hc : ∀ v, (1+r)*w v ≤ 1) (dis : Disjoint X Y) :
    2*r*blockCost F d w X Y ≤
      r^2*blockCost F d w X X + blockCost F d w Y Y +
        r*(log (1+r)/d.b)*(∑ x ∈ X, w x)+(∑ x ∈ Y, w x)/d.b := by
  have p := zero_lt_one.trans_le hr
  have n := log_le_sub_one_of_pos (show 0 < 1+1/r by positivity)
  have a₀ : r*(log (1+1/r)/d.b) ≤ 1/(d.b:ℝ) := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ d.length.le
    have eq : r*(1+1/r-1)=1 := by field_simp; ring
    exact (mul_le_mul_of_nonneg_left n p.le).trans_eq eq
  have h := mul_le_mul_of_nonneg_right a₀ (sum_nonneg (s:=Y) (fun x _ => s.non x))
  rw [div_mul_eq_mul_div,one_mul] at h
  linarith only [two_prices s ha hr hc dis,h]

theorem block_cap (s : Best F d a U w) (ha : 0 < a) (X Y : Finset V) :
    blockCost F d w X Y ≤ ∑ x ∈ X, w x := by
  refine sum_le_sum fun x _ => ?_
  rcases (s.non x).eq_or_lt with hn|hn
  · simp [← hn]
  have sub := sum_le_sum_of_subset_of_nonneg (subset_univ Y)
    (f:=fun y => F.unitCost d x y * w y) (fun y _ _ => mul_nonneg
      (cost_range _ _ _ _).1 (s.non y))
  have h := mul_le_mul_of_nonneg_left (sub.trans (s.price ha hn)) hn.le
  simpa only [mul_sum,mul_one,mul_left_comm (w x)] using h

omit [Fintype V] in
theorem opposite_cost (F : Network V I) (d : Rates) (w : V → ℝ)
    (different : ∀ x ∈ X, ∀ y ∈ Y, F.tag x ≠ F.tag y) :
    d.t*blockCost F d w X Y =
      ∑ x ∈ X, w x * ∑ y ∈ F.near Y x, w y := by
  unfold blockCost
  rw [mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [Network.near,sum_filter,mul_sum,mul_sum]
  refine sum_congr rfl fun y hy => ?_
  by_cases e : F.graph.Adj x y
  · rw [Network.unitCost,if_pos e,if_neg (different x hx y hy),if_pos e,
      ← mul_assoc,mul_one_div_cancel d.pos.ne',one_mul]
  simp [Network.unitCost,e]

end

end Erdos917.Variation
