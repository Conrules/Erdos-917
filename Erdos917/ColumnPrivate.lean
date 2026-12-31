import Erdos917.ColumnPairs
import Erdos917.FitResidual

/-!
# Private selections inside and outside a block representation
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

open TraceFit Rooted Avoiding EdgeRows

variable {V : Type*} {G F : SimpleGraph V} {X Y : Finset V}
  {P Q : V → V → Prop} {b r m k t : ℕ} {x y p q : V}
  {U : Fin r → V × Fin b → ℚ}


theorem represented_private {S : Finset V} (rep : Represents G X P U) (sub : S ⊆ X)
    (priv : ∀ x ∈ S, ∃ p, P p x ∧ G.Adj x p ∧ ∀ z ∈ S, G.Adj z p → z = x) :
    S.card * b ≤ r := by
  let g : Fin r → S × Fin b → ℚ := fun j v => U j (v.1.val,v.2)
  let B := span ℚ (Set.range g)
  have bound : finrank ℚ B ≤ Fintype.card (Fin r) := finrank_range_le_card g
  have inside : ∀ z ∈ (univ : Finset (S × Fin b)), unitAt z ∈ B := by
    rintro ⟨⟨x,hx⟩,i⟩ _
    obtain ⟨p, px, xp, one⟩ := priv x hx
    obtain ⟨c, unit, supp⟩ := rep p x (sub hx) xp.symm px i
    have eq : unitAt ((⟨x,hx⟩ : S),i) = ∑ j, c j • g j := by
      funext w
      rw [unit_value]
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      change _ = value U c (w.1.val,w.2)
      by_cases e : w = ((⟨x,hx⟩ : S),i)
      · subst w
        rw [if_pos rfl]
        exact unit.symm
      rw [if_neg e]
      by_contra h
      obtain ⟨pz, copy⟩ := supp _ (sub w.1.property) w.2 (Ne.symm h)
      have same := one w.1.val w.1.property pz.symm
      exact e (Prod.ext (Subtype.ext same) (copy same))
    rw [eq]
    exact B.sum_mem fun j _ => B.smul_mem _ (subset_span ⟨j,rfl⟩)
  have h := (units_le _ B inside).trans bound
  rwa [card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
    Fintype.card_fin] at h

theorem fitted_private {S : Finset V} (rep : Fits G X P t) (sub : S ⊆ X)
    (priv : ∀ x ∈ S, ∃ p, P p x ∧ G.Adj x p ∧ ∀ z ∈ S, G.Adj z p → z = x) :
    S.card ≤ t := by
  obtain ⟨b,r,hb,cost,U,fit⟩ := rep
  exact le_of_mul_le_mul_right ((represented_private fit sub priv).trans
    (cost.trans (Nat.mul_comm b t).le)) hb

/-- An arbitrary private selection splits at the predicate of fitted
incidences. No matching bound on the ambient graph is needed. -/
theorem private_sum (rep : Fits G X P t) (rem : Residual G X P m) :
    TraceBound G X (t+m) := by
  intro S sub h
  have ex : ∀ x ∈ S, ∃ p, G.Adj x p ∧ ∀ z ∈ S, G.Adj z p → z = x := h
  let pred := fun x => ∃ p, P p x ∧ G.Adj x p ∧ ∀ z ∈ S, G.Adj z p → z = x
  have hf : (S.filter pred).card ≤ t := by
    apply fitted_private rep ((filter_subset _ _).trans sub)
    intro x hx
    obtain ⟨p,px,xp,only⟩ := (mem_filter.mp hx).2
    exact ⟨p,px,xp,fun z hz => only z (mem_filter.mp hz).1⟩
  have hr : (S.filter fun x => ¬pred x).card ≤ m := by
    apply rem _ ((filter_subset _ _).trans sub)
    intro x hx
    obtain ⟨a, no⟩ := mem_filter.mp hx
    obtain ⟨p, xp, only⟩ := ex x a
    refine ⟨p, fun px => no ⟨p,px,xp,only⟩, xp, fun z hz => only z (mem_filter.mp hz).1⟩
  exact (card_filter_add_card_filter_not pred).symm.le.trans (Nat.add_le_add hf hr)

end Erdos917.ColumnElim
