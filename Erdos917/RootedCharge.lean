import Erdos917.RootedWidth

/-!
# A weighted charge for each edge of a subgraph of a neighborhood
-/

namespace Erdos917.Rooted
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {H S : Finset V} {v a y : V}

theorem hits_nonneg (G : SimpleGraph V) (H : Finset V) (v a y : V) :
    0 ≤ hits G H v a y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

theorem hits_mono (G : SimpleGraph V) (sub : S ⊆ H) (v a y : V) :
    hits G S v a y ≤ hits G H v a y := by
  have nn (x z : V) : 0 ≤ if Sole G v a x z y then (1:ℝ) else 0 := by split <;> norm_num
  unfold hits
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
    (fun x _ _ => sum_nonneg fun z _ => nn x z))
  exact sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => nn x z)

variable [Fintype V]

theorem weighted_charge (crit : EdgeCritical G 5) (le : F ≤ G)
    (sub : H ⊆ outNbr G v) (ha : a ∈ H) (hy : y ∈ within F H a) :
    deg F H y^2 / scale G (within F H y) ≤ deg F H y + hits G H v a y := by
  let S := within F H y
  have ss : S ⊆ H := filter_subset _ _
  have fixed : within G S y = S := within_fixed le H y
  have mem : a ∈ within G S y := by
    rw [fixed]
    exact mem_within.mpr ⟨ha,(mem_within.mp hy).2.symm⟩
  have small : TraceBound G (within G S y) (width G S) := by
    rw [fixed]
    exact width_bound _ _
  have bound := single_charge crit (ss.trans sub)
    ((mem_outNbr G).mp (sub (mem_within.mp hy).1)) mem small
  have eq : deg G S y = deg F H y := by unfold deg; rw [fixed]
  rw [eq] at bound
  apply (div_le_iff₀ (scale_pos _ _)).mpr
  change _ ≤ _ * ((width G S : ℝ)+2)
  have cmp := mul_le_mul_of_nonneg_left (hits_mono G ss v a y)
    (Nat.cast_nonneg (α := ℝ) (width G S))
  linarith only [bound,cmp,hits_nonneg G H v a y]

end Erdos917.Rooted
