import Erdos917.VariationTrade
import Erdos917.VariationTriangle

/-!
# An arbitrary set of incoming neighbors at a pivot
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge Real

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {x y z : V}
  {S U W X Y : Finset V} {w g : V → ℝ} {a b r q : ℝ}

def incoming (F : Network V I) (z : V) : Finset V :=
  univ.filter fun x => z ∈ F.seeds x

def mixedAt (F : Network V I) (w : V → ℝ) (z : V) : ℝ :=
  ∑ x, ∑ y, if F.mixed x y z then w x*w y else 0

theorem incoming_mem : x ∈ incoming F z ↔ z ∈ F.seeds x := by
  simp [incoming]

theorem incoming_ne (left : X ⊆ incoming F z) (right : Y ⊆ F.part (F.tag z))
    (hx : x ∈ X) (hy : y ∈ Y) : F.tag x ≠ F.tag y := by
  rw [in_part.mp (right hy)]
  exact Ne.symm (in_seeds.mp (incoming_mem.mp (left hx))).2.1

theorem incoming_disjoint (left : X ⊆ incoming F z) (right : Y ⊆ F.part (F.tag z)) :
    Disjoint X Y := disjoint_left.mpr fun _ hx hy => incoming_ne left right hx hy rfl

theorem incoming_cost (hn : ∀ v, 0 ≤ w v) (left : X ⊆ incoming F z) (d : Rates) :
    blockCost F d w X X ≤ mixedAt F w z := by
  rw [block_sum,mixedAt]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  have hx := hn x
  have hy := hn y
  have n : 0 ≤ if F.mixed x y z then w x*w y else 0 := by split <;> positivity
  by_cases ax : x ∈ X
  swap
  · simpa [ax] using n
  by_cases ay : y ∈ X
  swap
  · simpa [ay] using n
  rw [if_pos ax,if_pos ay]
  by_cases e : F.graph.Adj x y
  · rw [if_pos (two_seeds e (incoming_mem.mp (left ax)) (incoming_mem.mp (left ay)))]
    exact mul_le_of_le_one_left (by positivity) (cost_range _ _ _ _).2
  simpa [Network.unitCost,e] using n

theorem mixedAt_total (F : Network V I) (w : V → ℝ) :
    ∑ z, w z*mixedAt F w z = total F.mixed w := by
  rw [← rotate]
  simp only [mixedAt,mul_sum,triple]
  refine sum_congr rfl fun z _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split <;> ring

theorem incoming_total (s : Best F d a U w) (ha : 0 < a) :
    (∑ z, w z*∑ x ∈ incoming F z, w x) ≤ d.t*∑ x, w x := by
  simp only [incoming,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_filter,show univ.filter (fun z => z ∈ F.seeds x)=F.seeds x by ext; simp,
      ← sum_mul]
  rcases (s.non x).eq_or_lt with hx|hx
  · simp [← hx]
  exact mul_le_mul_of_nonneg_right
    ((sum_le_sum_of_subset_of_nonneg (show F.seeds x ⊆ F.far x from filter_subset _ _)
      (fun y _ _ => s.non y)).trans (s.other ha hx)) hx.le

end

end Erdos917.Variation
