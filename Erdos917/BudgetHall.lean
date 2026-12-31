import Erdos917.BudgetCover

/-!
# Preserving a maximum independent set with a matching certificate
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}
    {C : Finset V}

/-- A matching out of the complement certifies maximal cardinality,
even after part of the ambient set has been removed. -/
theorem of_injection (sub : U ⊆ A) (ind : ∀ x ∈ U, ∀ y ∈ U, ¬G.Adj x y)
    (into : ∀ x ∈ A \ U, f x ∈ U) (edge : ∀ x ∈ A \ U, G.Adj x (f x))
    (inj : Set.InjOn f (↑(A \ U) : Set V)) :
    CoverMatch G A U f := by
  refine ⟨⟨sub,ind,?_⟩,into,edge,inj⟩
  intro R inc stab
  have left : R \ U ⊆ A \ U := by
    intro z hz
    obtain ⟨mem,no⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨inc mem,no⟩
  have image : (R \ U).image f ⊆ U \ R := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact mem_sdiff.mpr ⟨into _ (left hp),
      fun m => stab _ (mem_sdiff.mp hp).1 _ m (edge _ (left hp))⟩
  have bound := card_le_card image
  have small : Set.InjOn f (↑(R \ U) : Set V) :=
    fun _ hx _ hy => inj (left hx) (left hy)
  rw [card_image_iff.mpr small] at bound
  have h1 := card_sdiff_add_card_inter R U
  have h2 := card_sdiff_add_card_inter U R
  rw [inter_comm U R] at h2
  omega

noncomputable def neighbors (G : SimpleGraph V) (U C : Finset V) :=
  U.filter fun y => ∃ x ∈ C, G.Adj x y

theorem neighbors_iff : y ∈ neighbors G U C ↔ y ∈ U ∧ ∃ x ∈ C, G.Adj x y :=
  mem_filter

theorem hall_match (sub : U ⊆ A) (ind : ∀ x ∈ U, ∀ y ∈ U, ¬G.Adj x y)
    (hall : ∀ C ⊆ A \ U, C.card ≤ (neighbors G U C).card) :
    ∃ f, CoverMatch G A U f := by
  let K := A \ U
  let t (x : K) := U.filter (G.Adj x.val)
  have test (s : Finset K) : s.card ≤ (s.biUnion t).card := by
    let C := s.image Subtype.val
    have cap : C ⊆ K := by
      intro x hx
      obtain ⟨p,_,rfl⟩ := mem_image.mp hx
      exact p.property
    have eq : C.card = s.card := card_image_of_injective _ Subtype.val_injective
    rw [← eq]
    refine (hall C cap).trans (card_le_card ?_)
    intro y hy
    obtain ⟨hu,x,hx,e⟩ := neighbors_iff.mp hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hu,e⟩⟩
  obtain ⟨f,inj,ok⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp test
  let g (x : V) := if hx : x ∈ K then f ⟨x,hx⟩ else x
  have eq (x) (hx : x ∈ K) : g x = f ⟨x,hx⟩ := dif_pos hx
  refine ⟨g,of_injection sub ind ?_ ?_ ?_⟩
  · intro x hx
    rw [eq _ hx]
    exact (mem_filter.mp (ok ⟨x,hx⟩)).1
  · intro x hx
    rw [eq _ hx]
    exact (mem_filter.mp (ok ⟨x,hx⟩)).2
  · intro x hx y hy e
    rw [eq _ hx,eq _ hy] at e
    exact congrArg Subtype.val (inj e)

end Erdos917.Budget
