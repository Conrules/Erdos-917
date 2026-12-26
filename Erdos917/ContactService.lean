import Erdos917.ContactColors
import Erdos917.ShoreData

/-!
# External witnesses for the reached parts of the three shores

The exterior set contains only points outside a shore that miss
the opposite anchor and have an original edge to the reached part.
Large shores use exactly the reported cover size. A small shore can
lose at most two points in this estimate.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c p : V}
    {m b' q : ℕ} {T I A : Finset V}

noncomputable def service (G F : SimpleGraph V) (a b c : V) :=
  (absent F a \ shore F a b c) ∩ contact G (reached G F a b c)

theorem WitnessSet.hit_count (h : WitnessSet G F a A T)
    (ind : ∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y) :
    T.card ≤ (A \ I).card + ((absent F a \ A) ∩ contact G T).card := by
  choose u hu using fun x : T => h.witnesses x x.property
  have off (x : T) : u x ∉ T := fun hx => h.ind _ x.property _ hx (hu x).2.1
  let f (x : T) := if x.val ∈ I then u x else x.val
  have inj : Function.Injective f := by
    intro x y eq
    unfold f at eq
    split at eq <;> split at eq
    · exact Subtype.ext ((hu y).2.2 _ x.property (eq ▸ (hu x).2.1))
    · exact (off x (eq.symm ▸ y.property)).elim
    · exact (off y (eq ▸ x.property)).elim
    exact Subtype.ext eq
  have sub : univ.image f ⊆ (A \ I) ∪ ((absent F a \ A) ∩ contact G T) := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    unfold f
    split
    · rename_i hx
      by_cases mem : u x ∈ A
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem,fun hi => ind _ hx _ hi (hu x).2.1⟩)
      exact mem_union_right _ (mem_inter.mpr
        ⟨mem_sdiff.mpr ⟨(mem_absent F).mpr (hu x).1,mem⟩,
          mem_contact.mpr ⟨x,x.property,(hu x).2.1.symm⟩⟩)
    · rename_i hx
      exact mem_union_left _ (mem_sdiff.mpr ⟨h.sub x.property,hx⟩)
  have cnt := (card_le_card sub).trans (card_union_le _ _)
  rwa [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at cnt

theorem ShoreData.hit_bound (h : ShoreData G F a (shore F a b c) m b' q)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G) :
    (reached G F a b c).card ≤ m + (service G F a b c).card + 2 ∧
      (reached G F a b c).card + q ≤ (shore F a b c).card := by
  refine ⟨?_,h.targets _ inter_subset_left (t.reached_set crit nar le)⟩
  by_cases big : 3 ≤ (shore F a b c).card
  · obtain ⟨I,ind,eq⟩ := h.exactCover big
    have hit := (t.reached_set crit nar le big).hit_count ind.ind
    rw [eq] at hit
    exact hit.trans (Nat.le_add_right _ _)
  have bound : (reached G F a b c).card ≤ (shore F a b c).card :=
    card_le_card inter_subset_left
  omega

theorem AnchorTriple.little_inter (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) :
    (contact G (common3 F a b c)).card ≤ (contact G (common3 F a b c) \ common3 F a b c).card + 2 := by
  let A := common3 F a b c
  by_cases big : 3 ≤ A.card
  · have sub : contact G A ⊆ contact G A \ A := by
      intro p hp
      obtain ⟨z,hz,pz⟩ := mem_contact.mp hp
      exact mem_sdiff.mpr ⟨hp,fun h => t.common_independent crit nar le big h hz pz⟩
    exact (card_le_card sub).trans (Nat.le_add_right _ _)
  have raw : (contact G A).card ≤ (contact G A \ A).card + A.card := card_le_card_sdiff_add_card
  exact raw.trans (Nat.add_le_add_left (by omega) _)

end Erdos917
