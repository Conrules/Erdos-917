import Erdos917.VariationPure
import Erdos917.VariationLower

/-!
# An arbitrary multiplier for the total overlap and a necessary triangle count
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge Real

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {x y z : V}
  {S U W X Y : Finset V} {w g : V → ℝ} {a b r q : ℝ}

theorem joint_upper (s : Best F d a U w) (ha : 0 < a) (hr : 1 ≤ r)
    (hc : ∀ v, (1+r)*w v ≤ 1) :
    2*r*total (hot F) w ≤
      d.t*(r^2*total F.mixed w+total (internalTri F) w+
        r*(log (1+r)/d.b)*(d.t*∑ x, w x)+(∑ y, w y)/d.b) := by
  have h (z : V) (_ : z ∈ univ) :
      2*r*(w z*∑ x ∈ incoming F z, w x*∑ y ∈ F.near (F.inside z) x, w y) ≤
      d.t*(r^2*(w z*mixedAt F w z)+w z*blockCost F d w (F.inside z) (F.inside z)+
        r*(log (1+r)/d.b)*(w z*∑ x ∈ incoming F z, w x)+
        (w z*∑ y ∈ F.inside z, w y)/d.b) := by
    have right : F.inside z ⊆ F.part (F.tag z) := filter_subset _ _
    have h := pivot_range s ha hr hc (Subset.refl (incoming F z)) right
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [mul_le_mul_of_nonneg_left h (s.non z)]
  have k := sum_le_sum h
  rw [← mul_sum,orbitHot,← mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,← sum_div,mixedAt_total,internal_total] at k
  have n := log_nonneg (show 1 ≤ 1+r by linarith)
  have p := zero_lt_one.trans_le hr
  exact k.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (incoming_total s ha) (by positivity)))
    (div_le_div_of_nonneg_right (within_bound s ha) d.length.le)) d.pos.le)

theorem needed_triangles (s : Best F d a U w) (ha : 0 < a) (hr : 1 ≤ r)
    (hc : ∀ v, (1+r)*w v ≤ 1) :
    (90*r-d.t^2*r*(log (1+r)/d.b)-d.t/(d.b:ℝ))*(∑ x, w x) ≤
      (2*r+d.t*r^2)*total F.mixed w+d.t*total (internalTri F) w := by
  have u := joint_upper s ha hr hc
  have h (x : V) : 2*w x ≤ 1 := by
    linarith only [hc x,mul_le_mul_of_nonneg_right hr (s.non x)]
  have p := zero_lt_one.trans_le hr
  simp only [div_eq_mul_inv] at u ⊢
  linarith only [u,mul_le_mul_of_nonneg_left (lower s ha h)
    (show 0 ≤ 2*r by positivity)]

theorem weighted_obstruction (s : Best F d a U w) (ha : 0 < a) (hr : 1 ≤ r)
    (hc : ∀ v, (1+r)*w v ≤ 1)
    (scale : d.t^2*log (1+r) ≤ 40*d.b) :
    49*r*(∑ x, w x) ≤ (2*r+d.t*r^2)*total F.mixed w+
      d.t*total (internalTri F) w := by
  have p := zero_lt_one.trans_le hr
  have m : d.t^2*(log (1+r)/d.b) ≤ 40 := by
    rw [← mul_div_assoc,div_le_iff₀ d.length]
    exact scale
  have n : d.t/(d.b:ℝ) ≤ 1 := by
    rw [div_le_iff₀ d.length]
    linarith only [d.wide,d.size]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun x _ => s.non x))
    (needed_triangles s ha hr hc)
  linarith only [hr,n,mul_le_mul_of_nonneg_left m p.le]

end

end Erdos917.Variation
