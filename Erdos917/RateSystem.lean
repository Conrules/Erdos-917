import Erdos917.RatePlaces
import Erdos917.LinkedProgram

/-!
# Combining the private links and matched placements
-/

namespace Erdos917.Slots.Expanded
noncomputable section

def rateLinked (τ : ℕ) (p : LinkedPrices) : Rows where
  lines := (rateRefined τ p.old).lines
  bounds := (rateRefined τ p.old).bounds ++ privateForms 0 1 0 p.links ++
    privateForms 1 0 1 p.links ++ privateForms 2 0 1 p.links ++
    ratePlaceForms τ 0 1 1 p.places ++ ratePlaceForms τ 1 0 2 p.places

end
end Erdos917.Slots.Expanded

namespace Erdos917.Accounts
open SimpleGraph Slots Slots.Expanded
open scoped Classical

variable {τ : ℕ} {t : Data} {x y z : Loss} {w L R : ℝ}

theorem RateLinked.valid (c : RateLinked τ t x y z w L R) (p : LinkedPrices)
    (small : ∀ k ∈ p.links, k ≤ 64) :
    (rateLinked τ p).Valid (t.expanded x y z) := by
  have h := c.base.old
  have original := c.base.valid p.old
  have left := c.base.split.combined
  have ll : L ≤ t.left-w := (le_add_of_nonneg_right c.base.split.nonRight).trans left
  have rr : R ≤ t.left-w := (le_add_of_nonneg_left c.base.split.nonLeft).trans left
  refine ⟨original.1,?_⟩
  simp only [rateLinked,List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨original.2,
    h.viewA.private_forms h.second h.first h c.privateLinks.first small⟩,
    h.viewB.private_forms h.first h.second h c.privateLinks.second small⟩,
    h.viewD.private_forms h.first h.second h c.privateLinks.third small⟩,
    h.viewA.rate_place_forms h.second h h.second.out c.placement.left ll _⟩,
    h.viewB.rate_place_forms h.first h h.third.out c.placement.right rr _⟩

end Erdos917.Accounts