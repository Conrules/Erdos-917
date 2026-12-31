import Erdos917.ProfileColumnCut

/-!
# Selecting the rows missed by one or more contacts
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d α μ : ℕ} {q θ β δ E τ η : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}
  {Ω : ℝ} {κ ν : ℕ}
  {D H X₁ Y₁ : Finset V} {i j : Fin 5} {M m l t g : ℝ}
  {T : Finset (V × V)} {K : Finset V} {ω : V × V → ℝ} {ϕ : V → ℝ}
  {Z : V → Finset V} {L₀ : V → Prop}
  {J D₁ D₂ : Finset V} {d₀ : V → ℕ}

noncomputable def sheltered (G : SimpleGraph V) (A U P J : Finset V) : Finset V :=
  U.filter fun v => ∃ p ∈ P, G.Adj p v ∧ A \ hits G A p ⊆ J

theorem sheltered_sub : sheltered G A U P J ⊆ U := filter_subset _ _

theorem sheltered_mono (h : J ⊆ D) :
    sheltered G A U P J ⊆ sheltered G A U P D := by
  intro v vm
  obtain ⟨u,p,hp,pv,inc⟩ := mem_filter.mp vm
  exact mem_filter.mpr ⟨u,p,hp,pv,inc.trans h⟩

theorem sheltered_hits (inP : p ∈ P) (h : A \ hits G A p ⊆ J) :
    hits G U p ⊆ sheltered G A U P J := by
  intro v hv
  obtain ⟨vu,vp⟩ := hits_iff.mp hv
  exact mem_filter.mpr ⟨vu,p,inP,vp.symm,h⟩

structure ContactCut (G : SimpleGraph V) (A U P J : Finset V) : Prop where
  inside : J ⊆ A
  optimal : ∀ D ⊆ A, (sheltered G A U P D).card+J.card ≤
    (sheltered G A U P J).card+D.card

theorem contact_cut (G : SimpleGraph V) (A U P : Finset V) :
    ∃ J, ContactCut G A U P J := by
  obtain ⟨J,inJ,opt⟩ := exists_max_image A.powerset
    (fun D => (sheltered G A U P D).card+(A \ D).card)
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  have ja := mem_powerset.mp inJ
  refine ⟨J,ja,fun D md => ?_⟩
  have h := opt D (mem_powerset.mpr md)
  have a := card_sdiff_add_card_eq_card md
  have b := card_sdiff_add_card_eq_card ja
  omega

theorem ContactCut.size (c : ContactCut G A U P J) :
    J.card ≤ (sheltered G A U P J).card := by
  have h := c.optimal ∅ (empty_subset _)
  rw [card_empty] at h
  omega

theorem ContactCut.excess (c : ContactCut G A U P J) (inP : p ∈ P) :
    (hits G U p).card + (hits G A p).card + J.card ≤
      A.card + (sheltered G A U P J).card := by
  have own := c.optimal (A \ hits G A p) sdiff_subset
  have hit := card_le_card (sheltered_hits (G := G) (U := U) (A := A) inP (Subset.refl _))
  have sz : (A \ hits G A p).card + (hits G A p).card = A.card :=
    card_sdiff_add_card_eq_card hits_sub
  omega

theorem ContactCut.remaining (c : ContactCut G A U P J) (inP : p ∈ P) :
    (hits G (U \ sheltered G A U P J) p).card + (hits G A p).card ≤ A.card := by
  let D := J ∪ (A \ hits G A p)
  let K := sheltered G A U P J
  have own := c.optimal D (union_subset c.inside sdiff_subset)
  have small : K ⊆ sheltered G A U P D := sheltered_mono subset_union_left
  have large : hits G U p ⊆ sheltered G A U P D := sheltered_hits inP subset_union_right
  have extra : hits G (U \ K) p ⊆ hits G U p \ K := by
    intro v vm
    obtain ⟨u,vp⟩ := hits_iff.mp vm
    obtain ⟨u',ne⟩ := mem_sdiff.mp u
    exact mem_sdiff.mpr ⟨hits_iff.mpr ⟨u',vp⟩,ne⟩
  have d : Disjoint K (hits G (U \ K) p) := by
    exact disjoint_left.mpr fun v vk vp => (mem_sdiff.mp (extra vp)).2 vk
  have inc := card_le_card (union_subset small (extra.trans (sdiff_subset.trans large)))
  rw [card_union_of_disjoint d] at inc
  have sz : (A \ hits G A p).card+(hits G A p).card = A.card :=
    card_sdiff_add_card_eq_card hits_sub
  have u : D.card ≤ J.card+(A \ hits G A p).card := card_union_le _ _
  change (hits G (U \ K) p).card + (hits G A p).card ≤ _
  change _ ≤ K.card+D.card at own
  omega

end Erdos917.Profile
