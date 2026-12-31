import Erdos917.VariationTriangle

/-!
# Increasing and decreasing weights on opposite sides of one charge
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

open Real

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {x y z : V}
  {S U W : Finset V} {w g : V → ℝ} {a r q : ℝ}

def source (F : Network V I) (z : V) : Finset V :=
  univ.filter fun x => z ∈ F.seeds x ∨ z ∈ F.inside x

def shiftAt (F : Network V I) (d : Rates) (w : V → ℝ) (z x : V) : ℝ :=
  if z ∈ F.seeds x then d.t*w x else if z ∈ F.inside x then -w x else 0

theorem shift_feasible (F : Network V I) (d : Rates) (non : ∀ v, 0 ≤ w v)
    (cap : ∀ v, (1+d.t)*w v ≤ 1) (z : V) :
    Feasible d.t (source F z) w (shiftAt F d w z) := by
  refine ⟨d.size,non,cap,?_,?_,?_⟩
  · intro x
    unfold shiftAt
    split_ifs <;> linarith only [non x,mul_nonneg d.pos.le (non x)]
  · intro x
    unfold shiftAt
    split_ifs <;> linarith only [non x,mul_nonneg d.pos.le (non x)]
  intro x out
  simp only [source,mem_filter,mem_univ,true_and,not_or] at out
  simp [shiftAt,out.1,out.2]

theorem source_sum (s : Best F d a U w) (ha : 0 < a) :
    (∑ z, w z*∑ x ∈ source F z, w x) ≤ (1+d.t)*∑ x, w x := by
  have eq (z : V) : w z*(∑ x ∈ source F z, w x) =
      ∑ x, (if z ∈ F.seeds x ∪ F.inside x then w x*w z else 0) := by
    rw [source,sum_filter,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [mem_union]
    split <;> ring
  simp_rw [eq]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_filter,show univ.filter (fun z => z ∈ F.seeds x ∪ F.inside x) =
    F.seeds x ∪ F.inside x by ext; simp,← mul_sum]
  rcases (s.non x).eq_or_lt with h|h
  · rw [← h,mul_zero,zero_mul]
  have sub : F.seeds x ∪ F.inside x ⊆ F.far x ∪ F.inside x :=
    union_subset_union (filter_subset _ _) (Subset.refl _)
  have step := sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => s.non z)
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ h.le
  have e : (∑ y ∈ F.far x ∪ F.inside x, w y)+(∑ y ∈ F.far x ∩ F.inside x, w y) =
      (∑ y ∈ F.far x, w y)+∑ y ∈ F.inside x, w y := sum_union_inter
  linarith only [step,s.own ha h,s.other ha h,e,
    sum_nonneg (s:=F.far x ∩ F.inside x) fun y _ => s.non y]

theorem shift_cost (s : Best F d a U w) (ha : 0 < a)
    (cap : ∀ v, (1+d.t)*w v ≤ 1)
    (size : d.t*(1+d.t)*log (1+d.t) ≤ d.b) :
    -(∑ x, w x) ≤ ∑ z, w z*F.penalty d (shiftAt F d w z) := by
  have h (z : V) (_ : z ∈ univ) := mul_le_mul_of_nonneg_left
    (curvature (shift_feasible F d s.non cap z) s ha) (s.non z)
  have u := sum_le_sum h
  have eq (z : V) : w z*(d.t*(log (1+d.t)/d.b*(∑ x ∈ source F z, w x))+
      F.penalty d (shiftAt F d w z)) =
      d.t*(log (1+d.t)/d.b)*(w z*∑ x ∈ source F z, w x)+
      w z*F.penalty d (shiftAt F d w z) := by ring
  simp only [eq,mul_zero,sum_const_zero,sum_add_distrib,← mul_sum] at u
  have pos := d.pos
  have non : 0 ≤ d.t*(log (1+d.t)/d.b) :=
    mul_nonneg pos.le (div_nonneg (log_nonneg (by linarith)) d.length.le)
  have k : d.t*(log (1+d.t)/d.b)*(1+d.t) ≤ 1 := by
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ d.length]
    linarith only [size]
  linarith only [u,mul_le_mul_of_nonneg_left (source_sum s ha) non,
    mul_le_mul_of_nonneg_right k (sum_nonneg (s:=univ) fun x _ => s.non x)]

end

end Erdos917.Variation
