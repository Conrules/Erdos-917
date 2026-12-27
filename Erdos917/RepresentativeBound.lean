import Erdos917.Representative
import Erdos917.Shore

/-!
# A representative on an independent shore
-/

namespace Erdos917.Representative
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}
    {A B U W : Finset V}

theorem left_count (le : F ≤ G) (A : Finset V)
    (ind : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y) (s : (↑U : Set V)) :
    Fintype.card {i : blockers G a U // s ∉ blockerRows G a U i} ≤
      (A \ U).card + lackIn F (absent F a \ A) s := by
  let D := (A \ U) ∪ (absent F a \ A).filter (fun p => ¬F.Adj s p)
  let f : {i : blockers G a U // s ∉ blockerRows G a U i} → V := fun i => i.val.val
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.ext h)
  have inc : univ.image f ⊆ D := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨no,x,hx,e⟩ := i.val.property
    by_cases mem : f i ∈ A
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem,fun hu => ind x hx _ hu e⟩)
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨(mem_absent F).mpr (fun hit => no (le hit)),mem⟩,
        fun h => i.property (le h)⟩)
  have bound := card_le_card inc
  rw [card_image_of_injective _ inj,card_univ] at bound
  exact bound.trans (card_union_le _ _)

omit [Fintype V] in
theorem right_count (le : F ≤ G) (s : (↑U : Set V)) :
    Fintype.card {y : (↑W : Set V) // ¬across G U W s y} ≤ lackIn F W s := by
  let f : {y : (↑W : Set V) // ¬across G U W s y} → V := fun y => y.val.val
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.ext h)
  have inc : univ.image f ⊆ W.filter (fun p => ¬F.Adj s p) := by
    intro p hp
    obtain ⟨y,_,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨y.val.property,fun e => y.property (le e)⟩
  have h := card_le_card inc
  rw [card_image_of_injective _ inj,card_univ] at h
  exact h

theorem anchor_product (an : Anchors G a b c U W) (crit : EdgeCritical G 5)
    (le : F ≤ G) (A : Finset V) (mw : ∀ y ∈ W, ¬ F.Adj b y)
    (iu : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y) (iw : ∀ x ∈ W, ∀ y ∈ W, ¬ G.Adj x y)
    (s : V) (hs : s ∈ U) :
    (U.card-((A \ U).card + lackIn F (absent F a \ A) s + 1)) *
      (2*W.card-lack F b-lackIn F W s) ≤ holes F U W := by
  let z : (↑U : Set V) := ⟨s,hs⟩
  have raw := product (an.certified crit) z
  have coe (S : Finset V) : Fintype.card (↑S : Set V) = S.card := by
    rw [Fintype.card_subtype]
    exact congrArg Finset.card (by ext; simp)
  rw [holes_across,coe U,coe W] at raw
  refine le_trans ?_ (raw.trans (holes_mono le (Subset.refl U) (Subset.refl W)))
  have l := left_count (a := a) le A iu z
  have r := right_count (W := W) le z
  have bnd := blockers_outside le mw iw
  have eq : z.val = s := rfl
  rw [eq] at l r
  apply Nat.mul_le_mul <;> omega

end Erdos917.Representative
