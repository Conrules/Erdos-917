import Erdos917.Additive
import Erdos917.Select

/-!
# Exclusive neighborhoods of an edge

The holes between the exclusive neighborhoods can be charged to
either endpoint. In either charge the overlap sum over the common
neighborhood is still available. This gives a lower bound that
uses the same set of holes for all triangles on a fixed edge.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (F : SimpleGraph V)

/-- Vertices missing a but adjacent to b, including a if ab is an edge. -/
noncomputable def wing (a b : V) := absent F a ∩ outNbr F b

/-- A common budget for every third vertex completing the edge. -/
noncomputable def crossLoss (a b : V) := holes F (wing F a b) (wing F b a)

theorem crossLoss_symm (a b : V) : crossLoss F a b = crossLoss F b a :=
  holes_reverse _ _ _

theorem shore_wing (a b c : V) : shore F a b c ⊆ wing F a b := by
  intro x hx
  exact mem_inter.mpr ⟨(mem_absent F).mpr ((mem_shore F).mp hx).2.1,
    (mem_outNbr F).mpr ((mem_shore F).mp hx).2.2.1⟩

theorem crossLoss_budget (a b : V) :
    crossLoss F a b + ∑ z ∈ outNbr F a ∩ outNbr F b, overlap F a z ≤ rowLoss F a := by
  have sep : Disjoint (wing F b a) (outNbr F a ∩ outNbr F b) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact (mem_absent F).mp (mem_inter.mp hx).1 ((mem_outNbr F).mp (mem_inter.mp hy).2)
  have sub : wing F b a ∪ outNbr F a ∩ outNbr F b ⊆ outNbr F a :=
    union_subset inter_subset_right inter_subset_left
  rw [crossLoss,holes_reverse]
  have upper := holes_mono (F := F) (G := F) le_rfl
    (Subset.refl (wing F b a)) (show wing F a b ⊆ absent F a from inter_subset_left)
  have total := sum_le_sum_of_subset (f := overlap F a) sub
  rw [sum_union sep] at total
  simp only [rowLoss,overlap_eq] at total ⊢
  exact (Nat.add_le_add_right upper _).trans total

theorem crossLoss_row (a b : V) : crossLoss F a b ≤ rowLoss F a :=
  (Nat.le_add_right _ _).trans (crossLoss_budget F a b)

theorem crossLoss_sum (a b : V) :
    (∑ z ∈ outNbr F a ∩ outNbr F b, ((overlap F a z : ℝ) + overlap F b z)) +
      2 * crossLoss F a b ≤ (rowLoss F a : ℝ) + rowLoss F b := by
  have h := crossLoss_budget F a b
  have k := crossLoss_budget F b a
  rw [crossLoss_symm,inter_comm] at k
  rw [sum_add_distrib,← Nat.cast_sum,← Nat.cast_sum]
  norm_cast
  omega

variable {F G : SimpleGraph V} {a b c : V}

theorem Narrow.cross_product (nar : Narrow G F) (crit : EdgeCritical G 5) (le : F ≤ G)
    (ab : F.Adj a b) (ac : F.Adj a c) (bc : F.Adj b c)
    (large : 3 ≤ (shore F b a c).card) :
    (2 * (shore F a b c).card - lack F a) * (2 * (shore F b a c).card - lack F b) ≤
    4 * crossLoss F a b := by
  have h := (shore_anchors ab ac bc).four_holes crit le nar
    (fun _ hx => ((mem_shore F).mp hx).2.1) (fun _ hy => ((mem_shore F).mp hy).2.1) large
  exact h.trans (Nat.mul_le_mul_left _ (holes_mono le (shore_wing F _ _ _) (shore_wing F _ _ _)))

end Erdos917
