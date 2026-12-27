import Erdos917.SplitSide

/-!
# One common residual for two disjoint exterior classes
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}

noncomputable def singlesBill (F : SimpleGraph V) (a b c : V) (B : Finset V) :=
  ∑ p ∈ B, residualCost F a b c p

theorem GreedyTriangle.singles_bound (h : GreedyTriangle F a b c) :
    singlesBill F a b c (singleView F b c a) + singlesBill F a b c (singleView F a b c)
      ≤ exteriorFree F a b c := by
  have dis : Disjoint (singleView F b c a) (singleView F a b c) := by
    simp only [Finset.disjoint_left,mem_singleView]
    tauto
  have sep : Disjoint (fourParts F a b c) (singleView F b c a ∪ singleView F a b c) := by
    simp only [Finset.disjoint_left,fourParts,mem_union,mem_shore,mem_common3,mem_singleView]
    tauto
  have pay := h.exterior sep
  rw [sum_union dis] at pay
  unfold singlesBill
  linarith only [pay,h.first c]

namespace Accounts

theorem split_of_shores (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5)
    (scr : Screened G F) (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2)
    {m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃ : ℕ}
    (u₁ : ShoreData G F a (shore F a b c) m₁ b₁ q₁)
    (u₂ : ShoreData G F b (shore F b c a) m₂ b₂ q₂) :
    SplitPrice (graphData F a b c m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃)
      (losses G F a b c m₁ q₁) (losses G F b c a m₂ q₂)
      (extraCost F (common3 F a b c) (cost F 4 c))
      (singlesBill F a b c (singleView F b c a)) (singlesBill F a b c (singleView F a b c)) := by
  have first : singleView F b c a ⊆ exterior F a b c := by
    intro v hv
    obtain ⟨_,neg,miss⟩ := mem_singleView.mp hv
    exact mem_sdiff.mpr ⟨(mem_absent F).mpr miss,fun m => neg ((mem_shore F).mp m).2.2.2⟩
  have second : singleView F a b c ⊆ exterior F b c a := by
    intro v hv
    obtain ⟨_,miss,neg⟩ := mem_singleView.mp hv
    exact mem_sdiff.mpr ⟨(mem_absent F).mpr miss,fun m => neg ((mem_shore F).mp m).2.2.1⟩
  refine ⟨?_,?_,sum_nonneg fun p _ => h.residual_nonneg p,
    sum_nonneg fun p _ => h.residual_nonneg p,?_⟩
  · have price := split_side h h.toAnchorTriple crit scr low u₁ h.chargeA first
      (fun _ hv => (mem_singleView.mp hv).1) (Or.inl rfl) rfl
    rw [singleView_count,miss_rotate F a b c] at price
    exact price
  · have price := split_side h h.toAnchorTriple.rotate crit scr low u₂ h.chargeB second
      (fun _ hv => (mem_singleView.mp hv).1) (Or.inr rfl)
      (S := cost F 4 a+cost F 4 b+cost F 4 c) (by ring)
    rw [singleView_count,common3_rotate F a b c] at price
    exact price
  rw [data_left,add_sub_cancel_right]
  exact h.singles_bound

end Accounts
end Erdos917
