import Erdos917.CentralPlaces
import Erdos917.CentralMatching

/-!
# A common system of rows without the three private batch hypotheses
-/

namespace Erdos917.Slots.Expanded
noncomputable section

def centralLinked (τ : ℕ) (p : LinkedPrices) : Rows where
  lines := (centralMatching τ p.old).lines
  bounds := (centralMatching τ p.old).bounds ++ privateForms 0 1 0 p.links ++
    privateForms 1 0 1 p.links ++ privateForms 2 0 1 p.links ++
    ratePlaceForms τ 0 1 1 p.places ++ ratePlaceForms τ 1 0 2 p.places

def centralCapped (τ : ℕ) (p : LinkedPrices) (ks : List (ℕ × ℕ)) : Rows where
  lines := (centralLinked τ p).lines
  bounds := (centralLinked τ p).bounds ++ rateCappedRows τ 0 1 ks ++ rateCappedRows τ 1 0 ks

end
end Erdos917.Slots.Expanded

namespace Erdos917.Accounts
open SimpleGraph Slots Slots.Expanded
open scoped Classical

variable {τ : ℕ} {t : Data} {x y z : Loss} {w L R : ℝ}

theorem CentralLinked.valid (c : CentralLinked τ t x y z w L R) (p : LinkedPrices)
    (small : ∀ k ∈ p.links, k ≤ 64) :
    (centralLinked τ p).Valid (t.expanded x y z) := by
  have h := c.base.old
  have original := c.base.matching_valid p.old
  have left := c.base.split.combined
  have ll : L ≤ t.left-w := (le_add_of_nonneg_right c.base.split.nonRight).trans left
  have rr : R ≤ t.left-w := (le_add_of_nonneg_left c.base.split.nonLeft).trans left
  refine ⟨original.1,?_⟩
  simp only [centralLinked,List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨original.2,
    h.viewA.central_private_forms h.second h.first h c.privateLinks.first small⟩,
    h.viewB.central_private_forms h.first h.second h c.privateLinks.second small⟩,
    h.viewD.central_private_forms h.first h.second h c.privateLinks.third small⟩,
    h.viewA.central_place_forms h.second h h.second.out c.placement.left ll _⟩,
    h.viewB.central_place_forms h.first h h.third.out c.placement.right rr _⟩

theorem CentralLinked.capped_valid (c : CentralLinked τ t x y z w L R) (h : RateFlowSet τ t z L R)
    (p : LinkedPrices) (small : ∀ k ∈ p.links, k ≤ 64) (ks : List (ℕ × ℕ)) :
    (centralCapped τ p ks).Valid (t.expanded x y z) := by
  have old := c.base.old
  have original := c.valid p small
  have left := c.base.split.combined
  have ll : L ≤ t.left-w := (le_add_of_nonneg_right c.base.split.nonRight).trans left
  have rr : R ≤ t.left-w := (le_add_of_nonneg_left c.base.split.nonLeft).trans left
  refine ⟨original.1,?_⟩
  simp only [centralCapped,List.forall_mem_append]
  exact ⟨⟨original.2,old.viewA.central_capped_rows old.second old rfl h.left ll ks⟩,
    old.viewB.central_capped_rows old.first old (add_comm _ _) h.right rr ks⟩

end Erdos917.Accounts
