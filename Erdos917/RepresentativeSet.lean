import Erdos917.RepresentativePair

/-!
# All six directions of the representative estimate
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}
    {m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃ : ℕ}

theorem representative_set (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (le : F ≤ G) (u₁ : ShoreData G F a (shore F a b c) m₁ b₁ q₁)
    (u₂ : ShoreData G F b (shore F b c a) m₂ b₂ q₂)
    (u₃ : ShoreData G F c (shore F c a b) m₃ b₃ q₃) :
    RepresentativeSet (graphData F a b c m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃)
      (losses G F a b c m₁ q₁) (losses G F b c a m₂ q₂) (losses G F c a b m₃ q₃) := by
  refine ⟨representative_pair t crit le u₁ u₂ u₃,?_,?_⟩
  · have pay := representative_pair t.rotate crit le u₂ u₃ u₁
    rw [common3_rotate F a b c] at pay
    exact pay
  have pay := representative_pair t.rotate.rotate crit le u₃ u₁ u₂
  rw [common3_rotate F b c a,common3_rotate F a b c] at pay
  exact pay

end Erdos917.Accounts
