import Erdos917.VariationShift

/-!
# Summing the change of edge costs over every pivot vertex
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {x y z : V}
  {S U W : Finset V} {w g : V → ℝ} {a r q : ℝ}

def neighbors (F : Network V I) (w : V → ℝ) (z x y : V) : ℝ :=
  if x ∈ F.inside z ∧ y ∈ F.inside z then w x*w y*w z else 0

theorem neighbor_sum (s : Best F d a U w) (ha : 0 < a) :
    (∑ z, ∑ x, ∑ y, neighbors F w z x y) ≤ ∑ z, w z := by
  refine sum_le_sum fun z _ => ?_
  have eq : (∑ x, ∑ y, neighbors F w z x y) =
      (∑ x ∈ F.inside z, w x)^2*w z := by
    have row (x : V) : (∑ y, neighbors F w z x y) =
        if x ∈ F.inside z then (∑ y ∈ F.inside z, w x*w y*w z) else 0 := by
      by_cases e : x ∈ F.inside z
      · simp [neighbors,e]
      simp [neighbors,e]
    simp_rw [row]
    rw [← sum_filter,show univ.filter (fun x => x ∈ F.inside z) = F.inside z by ext; simp]
    simp only [sq,← sum_mul,← mul_sum]
  rw [eq]
  rcases (s.non z).eq_or_lt with h|h
  · rw [← h,mul_zero]
  have a := pow_le_pow_left₀ (sum_nonneg (s:=F.inside z) fun x _ => s.non x) (s.own ha h) 2
  rw [one_pow] at a
  exact mul_le_of_le_one_left h.le a

theorem shift_pair (F : Network V I) (d : Rates) (non : ∀ v, 0 ≤ w v) (z x y : V) :
    w z*(F.unitCost d x y*(shiftAt F d w z x*shiftAt F d w z y))+
      triple (hot F) w x y z ≤ neighbors F w z x y + d.t^2*triple F.mixed w x y z := by
  have a := non x
  have b := non y
  have c := non z
  have dt := d.pos
  have lo := (cost_range F d x y).1
  have hi := (cost_range F d x y).2
  have A : 0 ≤ neighbors F w z x y := by unfold neighbors; split <;> positivity
  have B := mul_nonneg (sq_nonneg d.t) (triple_nn F.mixed non x y z)
  have nn := add_nonneg A B
  by_cases h : hot F x y z
  · have e : z ∉ F.seeds y := fun u =>
      (in_seeds.mp u).2.1 (in_inside.mp h.2.2).2
    rw [triple,if_pos h,shiftAt,if_pos h.2.1,shiftAt,if_neg e,if_pos h.2.2,hot_cost h]
    apply le_trans _ nn
    field_simp
    exact le_of_eq (by ring)
  rw [triple,if_neg h,add_zero]
  by_cases xy : F.graph.Adj x y
  swap
  · rw [Network.unitCost,if_neg xy,zero_mul,mul_zero]
    exact nn
  by_cases l : z ∈ F.seeds x
  · rw [shiftAt,if_pos l]
    by_cases r : z ∈ F.seeds y
    · have hit : triple F.mixed w x y z = w x*w y*w z := if_pos (two_seeds xy l r)
      rw [shiftAt,if_pos r,hit]
      apply le_add_of_nonneg_of_le A
      have u := mul_le_of_le_one_left (by positivity : 0 ≤ d.t*w x*(d.t*w y)) hi
      exact (mul_le_mul_of_nonneg_left u c).trans_eq (by ring)
    rw [shiftAt,if_neg r]
    refine le_trans (mul_nonpos_of_nonneg_of_nonpos c
      (mul_nonpos_of_nonneg_of_nonpos lo (mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_))) nn
    split <;> linarith only [b]
  rw [shiftAt,if_neg l]
  by_cases u : z ∈ F.inside x
  swap
  · rw [if_neg u,zero_mul,mul_zero,mul_zero]
    exact nn
  rw [if_pos u,shiftAt]
  by_cases r : z ∈ F.seeds y
  · rw [if_pos r]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos c
      (mul_nonpos_of_nonneg_of_nonpos lo
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr a) (by positivity)))) nn
  rw [if_neg r]
  by_cases v : z ∈ F.inside y
  · have e : x ∈ F.inside z ∧ y ∈ F.inside z :=
      ⟨in_inside.mpr ⟨(in_inside.mp u).1.symm,(in_inside.mp u).2.symm⟩,
       in_inside.mpr ⟨(in_inside.mp v).1.symm,(in_inside.mp v).2.symm⟩⟩
    rw [if_pos v,neg_mul_neg,neighbors,if_pos e]
    apply le_add_of_le_of_nonneg _ B
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (mul_nonneg a b) hi) c).trans_eq
      (by ring)
  rw [if_neg v,mul_zero,mul_zero,mul_zero]
  exact nn

theorem upper (s : Best F d a U w) (ha : 0 < a)
    (cap : ∀ v, (1+d.t)*w v ≤ 1)
    (size : d.t*(1+d.t)*Real.log (1+d.t) ≤ d.b) :
    total (hot F) w ≤ 2*(∑ x, w x) + d.t^2*total F.mixed w := by
  have h := sum_le_sum (s:=univ) fun z _ => sum_le_sum (s:=univ) fun x _ =>
    sum_le_sum (s:=univ) fun y _ => shift_pair F d s.non z x y
  simp only [sum_add_distrib,← mul_sum] at h
  rw [rotate (hot F),rotate F.mixed] at h
  have k := shift_cost s ha cap size
  unfold Network.penalty at k
  linarith only [neighbor_sum s ha,h,k]

end

end Erdos917.Variation
