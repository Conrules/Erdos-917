import Erdos917.WitnessSide
import Erdos917.StarCeiling

/-!
# The four witness inequalities at one greedy triangle
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

variable {τ : ℕ}
variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}

theorem witness_set (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5)
    (scr : Screened G F) (rate : TriangleRate F τ) (lim : τ ≤ 780)
    (low : totalCost F 4 < 0.398*(Fintype.card V : ℝ)^2)
    {m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃ : ℕ}
    (u₁ : ShoreData G F a (shore F a b c) m₁ b₁ q₁)
    (u₂ : ShoreData G F b (shore F b c a) m₂ b₂ q₂)
    (u₃ : ShoreData G F c (shore F c a b) m₃ b₃ q₃) :
    WitnessSet τ (graphData F a b c m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃)
      (singlesBill F a b c (singleView F b c a)) (singlesBill F a b c (singleView F a b c)) := by
  have feeA : extraCost F (singleView F b c a) (cost F 4 a) ≤
      singlesBill F a b c (singleView F b c a) :=
    sum_le_sum fun _ hx => (residual_first (mem_singleView.mp hx).2.2).symm.le
  have feeB : extraCost F (singleView F a c b) (cost F 4 b) ≤
      singlesBill F a b c (singleView F a c b) := by
    apply sum_le_sum
    intro x hx
    obtain ⟨ax,_,bx⟩ := mem_singleView.mp hx
    exact (residual_second ax bx).symm.le

  have cap := h.star_ceiling low lim
  have sm : τ ≤ 800 := by omega
  constructor
  · exact witness_side h.toAnchorTriple crit scr rate sm u₁ u₃ h.first h.chargeA.inside
      (fun x _ => h.first x) h.chargeD.inside feeA rfl cap
  have rev : AnchorTriple F b a c := ⟨h.ab.symm,h.bc,h.ac⟩
  have floor := h.chargeB.inside
  have third := h.chargeD.inside
  rw [shore_swap F b c a] at floor u₂
  rw [shore_swap F c a b] at third u₃
  have pay := witness_side (m₂ := m₁) (b₂ := b₁) (q₂ := q₁) rev crit scr rate sm u₂ u₃
    h.first floor (fun _ hx => h.second _ ((mem_outNbr F).mpr (mem_singleView.mp hx).1))
    third feeB (S := cost F 4 a+cost F 4 b+cost F 4 c) (by ring) cap
  have swap : singleView F a c b = singleView F a b c := by
    ext p
    simp only [mem_singleView]
    tauto
  rw [swap,side_swap F b a c,side_swap F a c b,side_swap F c b a,miss_flip F b a c] at pay
  exact pay

end Erdos917.Accounts
