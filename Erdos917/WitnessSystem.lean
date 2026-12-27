import Erdos917.CentralSystem
import Erdos917.RepresentativeForm
import Erdos917.RepresentativeSet
import Erdos917.WitnessForms

/-!
# Combining the representative and private-witness inequalities
-/

namespace Erdos917.Slots.Expanded
noncomputable section

structure WitnessPrices where
  old : LinkedPrices
  caps : List (ℕ × ℕ)
  representatives : List (ℕ × ℕ)
  pairs : List (ℕ × ℕ)
  demand : List (ℕ × ℕ)

def representedRows (ks : List (ℕ × ℕ)) : List Wide :=
  representativeRows 0 1 0 ks ++ representativeRows 0 2 2 ks ++
  representativeRows 1 0 0 ks ++ representativeRows 1 2 1 ks ++
  representativeRows 2 0 2 ks ++ representativeRows 2 1 1 ks

def witnessSystem (τ : ℕ) (p : WitnessPrices) : Rows where
  lines := (centralCapped τ p.old p.caps).lines
  bounds := (centralCapped τ p.old p.caps).bounds ++ representedRows p.representatives ++
    pairWitness τ 0 1 p.pairs ++ pairWitness τ 1 0 p.pairs ++
    thirdWitness τ 0 1 p.demand ++ thirdWitness τ 1 0 p.demand

end
end Erdos917.Slots.Expanded

namespace Erdos917.Accounts
open SimpleGraph Slots Slots.Expanded
open scoped Classical

variable {τ : ℕ} {t : Data} {x y z : Loss} {w L R : ℝ}

theorem RepresentativeSet.rows (c : RepresentativeSet t x y z)
    (h : Combined t x y z) (ks : List (ℕ × ℕ)) :
    ∀ e ∈ representedRows ks, 0 ≤ e.eval (t.expanded x y z) := by
  simp only [representedRows,List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨h.viewA.representative_rows h.second h.first.out c.first.next ks,
    h.viewA.representative_rows h.third h.first.back c.first.prev ks⟩,
    h.viewB.representative_rows h.first h.second.back c.second.prev ks⟩,
    h.viewB.representative_rows h.third h.second.out c.second.next ks⟩,
    h.viewD.representative_rows h.first h.third.out c.third.next ks⟩,
    h.viewD.representative_rows h.second h.third.back c.third.prev ks⟩

structure WitnessData (τ : ℕ) (t : Data) (x y z : Loss) (w L R : ℝ) : Prop where
  central : CentralLinked τ t x y z w L R
  flow : RateFlowSet τ t z L R
  repr : RepresentativeSet t x y z
  costs : WitnessSet τ t L R

theorem WitnessData.valid (c : WitnessData τ t x y z w L R)
    (p : WitnessPrices) (small : ∀ k ∈ p.old.links, k ≤ 64) :
    (witnessSystem τ p).Valid (t.expanded x y z) := by
  have h := c.central.base.old
  have base := c.central.capped_valid c.flow p.old small p.caps
  have s := c.central.base.split
  have ll : L ≤ t.left-w := (le_add_of_nonneg_right s.nonRight).trans s.combined
  have rr : R ≤ t.left-w := (le_add_of_nonneg_left s.nonLeft).trans s.combined
  obtain ⟨a,b⟩ := h.viewA.witness_forms h.second h c.costs.first ll p.pairs p.demand
  obtain ⟨d,e⟩ := h.viewB.witness_forms h.first h c.costs.second rr p.pairs p.demand
  refine ⟨base.1,?_⟩
  simp only [witnessSystem,List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨base.2,c.repr.rows h.toCombined p.representatives⟩,a⟩,d⟩,b⟩,e⟩

end Erdos917.Accounts
