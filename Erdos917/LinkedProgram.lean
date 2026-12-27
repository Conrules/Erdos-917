import Erdos917.PlaceProgram

/-!
# Adjoining the simultaneous private-link and placement inequalities
-/

namespace Erdos917.Slots.Expanded
noncomputable section

structure LinkedPrices where
  old : RefinedPrices
  links : List ℕ
  places : List (ℕ × ℕ)

def linked (p : LinkedPrices) : Rows where
  lines := (refined p.old).lines
  bounds := (refined p.old).bounds ++ privateForms 0 1 0 p.links ++
    privateForms 1 0 1 p.links ++ privateForms 2 0 1 p.links ++
    placeForms 0 1 1 p.places ++ placeForms 1 0 2 p.places

end
end Erdos917.Slots.Expanded

namespace Erdos917.Accounts
open SimpleGraph Slots Slots.Expanded
open scoped Classical

variable {t : Data} {x y z : Loss} {w L R : ℝ}

theorem Linked.valid (c : Linked t x y z w L R) (p : LinkedPrices)
    (small : ∀ k ∈ p.links, k ≤ 64) :
    (linked p).Valid (t.expanded x y z) := by
  have h := c.base.old
  have original := c.base.valid p.old
  have left := c.base.split.combined
  have ll : L ≤ t.left-w := (le_add_of_nonneg_right c.base.split.nonRight).trans left
  have rr : R ≤ t.left-w := (le_add_of_nonneg_left c.base.split.nonLeft).trans left
  refine ⟨original.1,?_⟩
  simp only [linked,List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨original.2,
    h.viewA.private_forms h.second h.first h c.privateLinks.first small⟩,
    h.viewB.private_forms h.first h.second h c.privateLinks.second small⟩,
    h.viewD.private_forms h.first h.second h c.privateLinks.third small⟩,
    h.viewA.place_forms h.second h h.second.out c.placement.left ll _⟩,
    h.viewB.place_forms h.first h h.third.out c.placement.right rr _⟩

theorem Linked.bound {p : LinkedPrices} {k : ℕ} (c : Linked t x y z w L R)
    (proof : Expanded.Proves (linked p) k) (small : ∀ j ∈ p.links, j ≤ 64) :
    (k : ℝ)*(t.n*t.n) ≤ 10000*t.C :=
  proof _ c.base.old.bounded_all c.base.old.payable_all (c.valid p small)

end Erdos917.Accounts