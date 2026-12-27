import Erdos917.ResidualCost

/-!
# Reserving the whole common-neighborhood excess

The residual outside all three shores and the common neighborhood
is available for the external witnesses. None of the excess on
the common neighborhood is used in this payment.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {F : SimpleGraph V} {a b c : V} {P : Finset V}

noncomputable def exteriorFree (F : SimpleGraph V) (a b c : V) : ℝ :=
  greedyFree F a b c - shoreExtra F a b c - extraCost F (common3 F a b c) (cost F 4 c)

noncomputable def fourParts (F : SimpleGraph V) (a b c : V) :=
  shore F a b c ∪ shore F b a c ∪ shore F c a b ∪ common3 F a b c

theorem four_parts_total (F : SimpleGraph V) (a b c : V) :
    (∑ x ∈ fourParts F a b c, residualCost F a b c x) =
      shoreExtra F a b c + extraCost F (common3 F a b c) (cost F 4 c) := by
  have d₁ : Disjoint (shore F a b c) (shore F b a c) := by
    simp only [Finset.disjoint_left,mem_shore]
    tauto
  have d₂ : Disjoint (shore F a b c ∪ shore F b a c) (shore F c a b) := by
    simp only [Finset.disjoint_left,mem_union,mem_shore]
    tauto
  have d₃ : Disjoint (shore F a b c ∪ shore F b a c ∪ shore F c a b) (common3 F a b c) := by
    simp only [Finset.disjoint_left,mem_union,mem_shore,mem_common3]
    tauto
  unfold fourParts shoreExtra extraCost
  rw [sum_union d₃,sum_union d₂,sum_union d₁]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · exact sum_congr rfl fun x hx => residual_first ((mem_shore F).mp hx).2.1
  · refine sum_congr rfl ?_
    intro x hx
    obtain ⟨_,hy,hx,_⟩ := (mem_shore F).mp hx
    exact residual_second hx hy
  · refine sum_congr rfl ?_
    intro x hx
    obtain ⟨_,_,u,v⟩ := (mem_shore F).mp hx
    exact residual_third u v
  refine sum_congr rfl ?_
  intro x hx
  obtain ⟨u,v,_⟩ := mem_common3.mp hx
  exact residual_third u v

theorem GreedyTriangle.exterior (h : GreedyTriangle F a b c)
    (sep : Disjoint (fourParts F a b c) P) :
    (∑ x ∈ P, residualCost F a b c x) + 3*(cost F 4 c-cost F 4 a) ≤
      exteriorFree F a b c := by
  have sub := sum_le_sum_of_subset_of_nonneg (subset_univ (fourParts F a b c ∪ P))
    (fun x _ _ => h.residual_nonneg x)
  rw [sum_union sep,four_parts_total] at sub
  unfold exteriorFree
  linarith only [sub,residual_total F a b c,h.first b]

theorem GreedyTriangle.exterior_floor (h : GreedyTriangle F a b c) :
    3*(cost F 4 c-cost F 4 a) ≤ exteriorFree F a b c := by
  simpa using h.exterior (P := ∅) (by simp)

theorem GreedyTriangle.exterior_nonneg (h : GreedyTriangle F a b c) :
    0 ≤ exteriorFree F a b c := by
  linarith only [h.exterior_floor,h.first c]

theorem GreedyTriangle.residual_upper (h : GreedyTriangle F a b c) (x : V) :
    cost F 4 x - cost F 4 c ≤ residualCost F a b c x := by
  by_cases hx : F.Adj a x
  · by_cases hy : F.Adj b x
    · exact (residual_third hx hy).symm.le
    rw [residual_second hx hy]
    linarith only [h.bc_cost]
  rw [residual_first hx]
  linarith only [h.first c]

end Erdos917
