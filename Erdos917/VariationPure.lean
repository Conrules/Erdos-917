import Erdos917.VariationOverlap

/-!
# The exact contribution of triangles inside a class
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge Real

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {x y z : V}
  {S U W X Y : Finset V} {w g : V → ℝ} {a b r q : ℝ}

def internalTri (F : Network V I) (x y z : V) : Prop :=
  F.graph.Adj x y ∧ x ∈ F.inside z ∧ y ∈ F.inside z

theorem internal_total (F : Network V I) (d : Rates) (w : V → ℝ) :
    ∑ z, w z*blockCost F d w (F.inside z) (F.inside z) = total (internalTri F) w := by
  rw [← rotate]
  simp only [block_sum,mul_sum]
  refine sum_congr rfl fun z _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hx : x ∈ F.inside z
  swap
  · simp [hx,triple,internalTri]
  by_cases hy : y ∈ F.inside z
  swap
  · simp [hy,triple,internalTri]
  have e := (in_inside.mp hx).2.trans (in_inside.mp hy).2.symm
  by_cases a : F.graph.Adj x y
  · simp [Network.unitCost,triple,internalTri,hx,hy,a,e]
    ring
  simp [Network.unitCost,triple,internalTri,a]

theorem within_bound (s : Best F d a U w) (ha : 0 < a) :
    (∑ z, w z*∑ x ∈ F.inside z, w x) ≤ ∑ z, w z := by
  refine sum_le_sum fun z _ => ?_
  rcases (s.non z).eq_or_lt with h|h
  · simp [← h]
  exact mul_le_of_le_one_right h.le (s.own ha h)

theorem internal_cap (s : Best F d a U w) (ha : 0 < a) :
    total (internalTri F) w ≤ ∑ z, w z := by
  rw [← internal_total F d]
  exact le_trans (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
    (block_cap s ha _ _) (s.non z)) (within_bound s ha)

theorem orbitHot (F : Network V I) (w : V → ℝ) :
    (∑ z, w z*∑ x ∈ incoming F z, w x*∑ y ∈ F.near (F.inside z) x, w y) =
      total (hot F) w := by
  rw [← rotate]
  have eq (z x y : V) : triple (hot F) w x y z =
      if z ∈ F.seeds x then
        if y ∈ F.near (F.inside z) x then w z*(w x*w y) else 0
      else 0 := by
    have a : z ∈ F.inside y ↔ y ∈ F.inside z := by
      rw [in_inside,in_inside,eq_comm (a:=F.tag z)]
      exact and_congr ⟨Adj.symm,Adj.symm⟩ Iff.rfl
    simp only [triple,hot,a,near_mem]
    split_ifs <;> first | ring1 | tauto
  simp_rw [eq]
  refine sum_congr rfl fun z _ => ?_
  rw [incoming,sum_filter,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : z ∈ F.seeds x
  · simp only [if_pos hx,← sum_filter,show univ.filter (fun y => y ∈ F.near (F.inside z) x)
      = F.near (F.inside z) x by ext; simp,← mul_sum]
  simp [hx]

end

end Erdos917.Variation
