import Erdos917.VariationArms

/-!
# Incoming vertices with high weight on a set of the pivot class
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge Real

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {x y z : V}
  {S U W X Y : Finset V} {w g : V → ℝ} {a b r q : ℝ}

theorem pivot_range (s : Best F d a U w) (ha : 0 < a) (hr : 1 ≤ r)
    (hc : ∀ v, (1+r)*w v ≤ 1) (left : X ⊆ incoming F z)
    (right : Y ⊆ F.part (F.tag z)) :
    2*r*(∑ x ∈ X, w x*∑ y ∈ F.near Y x, w y) ≤
    d.t*(r^2*mixedAt F w z+blockCost F d w Y Y+
      r*(log (1+r)/d.b)*(∑ x ∈ X, w x)+(∑ y ∈ Y, w y)/d.b) := by
  have h := two_charges s ha hr hc (incoming_disjoint left right)
  have e := mul_le_mul_of_nonneg_left (incoming_cost s.non left d) (sq_nonneg r)
  rw [← opposite_cost F d w (fun _ hx _ hy => incoming_ne left right hx hy)]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ d.pos.le
  linarith only [h,e]

def largeLinks (F : Network V I) (w : V → ℝ) (z : V) (Y : Finset V) (q : ℝ) : Finset V :=
  (incoming F z).filter fun x => q ≤ ∑ y ∈ F.near Y x, w y

theorem high_mass (s : Best F d a U w) (ha : 0 < a) (hr : 1 ≤ r)
    (hc : ∀ v, (1+r)*w v ≤ 1) (right : Y ⊆ F.part (F.tag z)) (q : ℝ) :
    (2*q-d.t*(log (1+r)/d.b))*r*(∑ x ∈ largeLinks F w z Y q, w x) ≤
      d.t*(r^2*mixedAt F w z + (1+1/(d.b:ℝ))*(∑ y ∈ Y, w y)) := by
  let L := largeLinks F w z Y q
  have h := pivot_range s ha hr hc (show L ⊆ incoming F z from filter_subset _ _) right
  have m : (∑ x ∈ L, w x)*q ≤ (∑ x ∈ L, w x * ∑ y ∈ F.near Y x, w y) := by
    rw [sum_mul]
    exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (mem_filter.mp hx).2 (s.non x)
  have n : 0 ≤ 2*r := by linarith
  change _ * r * (∑ x ∈ L, w x) ≤ _
  rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul]
  linarith only [h,mul_le_mul_of_nonneg_left m n,
    mul_le_mul_of_nonneg_left (block_cap s ha Y Y) d.pos.le]

theorem incoming_high (s : Best F d a U w) (ha : 0 < a) (hr : 1 ≤ r)
    (hc : ∀ v, (1+r)*w v ≤ 1) (q : ℝ) :
    (2*q-d.t*(log (1+r)/d.b))*r*
        (∑ z, w z*∑ x ∈ largeLinks F w z (F.inside z) q, w x) ≤
      d.t*(r^2*total F.mixed w+(1+1/(d.b:ℝ))*(∑ z, w z)) := by
  have h (z : V) (_ : z ∈ univ) :
      (2*q-d.t*(log (1+r)/d.b))*r*
        (w z*∑ x ∈ largeLinks F w z (F.inside z) q, w x) ≤
      d.t*(r^2*(w z*mixedAt F w z)+(1+1/(d.b:ℝ))*w z) := by
    rcases (s.non z).eq_or_lt with hz|hz
    · simp [← hz]
    have right : F.inside z ⊆ F.part (F.tag z) := filter_subset _ _
    have c := high_mass s ha hr hc right q
    have m := mul_le_mul_of_nonneg_left (s.own ha hz)
      (show 0 ≤ d.t*(1+1/(d.b:ℝ)) by have := d.pos; positivity)
    linarith only [mul_le_mul_of_nonneg_left c hz.le,mul_le_mul_of_nonneg_left m hz.le]
  have v := sum_le_sum h
  rw [← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,mixedAt_total] at v
  exact v

end

end Erdos917.Variation
