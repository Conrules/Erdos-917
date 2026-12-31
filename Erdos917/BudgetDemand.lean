import Erdos917.BudgetHall

/-!
# Matching size and Hall inequalities with a prescribed subset of left endpoints
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}
    {K L R X Y C : Finset V} {n k t : ℕ}

/-- The graph may supply the two shores as subsets of the same type.
In applications the shores of a matching are disjoint. -/
structure Pairing (G : SimpleGraph V) (X U : Finset V) (f : V → V) : Prop where
  into : ∀ x ∈ X, f x ∈ U
  edge : ∀ x ∈ X, G.Adj x (f x)
  inj : Set.InjOn f (↑X : Set V)

theorem pairing_cover (h : CoverMatch G A U f) : Pairing G (A \ U) U f :=
  ⟨h.mate,h.edge,h.inj⟩

theorem Pairing.restrict (h : Pairing G X U f) (sub : C ⊆ X) :
    Pairing G C U f :=
  ⟨fun x m => h.into x (sub m),fun x m => h.edge x (sub m),
    fun _ m _ n => h.inj (sub m) (sub n)⟩

theorem Pairing.hall (h : Pairing G X U f) (sub : C ⊆ X) :
    C.card ≤ (neighbors G U C).card := by
  apply card_le_card_of_injOn f _ (h.restrict sub).inj
  intro x hx
  exact neighbors_iff.mpr ⟨h.into _ (sub hx),x,hx,h.edge _ (sub hx)⟩

def Demand (G : SimpleGraph V) (R U : Finset V) (n : ℕ) : Prop :=
  ∀ S ⊆ U, n + S.card ≤ U.card + (neighbors G R S).card

theorem Demand.left (h : Demand G R U n) (sub : C ⊆ R) :
    n + C.card ≤ R.card + (neighbors G U C).card := by
  let S := U \ neighbors G U C
  have inc : neighbors G R S ⊆ R \ C := by
    intro x hx
    obtain ⟨m,y,hy,e⟩ := neighbors_iff.mp hx
    obtain ⟨yu,no⟩ := mem_sdiff.mp hy
    exact mem_sdiff.mpr ⟨m,fun t => no (neighbors_iff.mpr ⟨yu,x,t,e.symm⟩)⟩
  have az := h S sdiff_subset
  have bz := card_le_card inc
  have cz := card_sdiff_add_card_eq_card sub
  have dz : S.card + (neighbors G U C).card = U.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  omega

theorem Demand.cap (h : Demand G R U n) : n ≤ R.card := by
  have t := h U (Subset.refl _)
  have u : (neighbors G R U).card ≤ R.card := card_le_card (filter_subset _ _)
  omega

theorem Pairing.demand (h : Pairing G X U f) (sub : X ⊆ R) (le : n ≤ X.card) :
    Demand G R U n := by
  intro S su
  let Y := X \ neighbors G R S
  have inc : Y ⊆ X := sdiff_subset
  have map : Set.MapsTo f (↑Y : Set V) (↑(U \ S) : Set V) := by
    intro x hx
    obtain ⟨xx,no⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨h.into _ xx,fun m =>
      no (neighbors_iff.mpr ⟨sub xx,f x,m,(h.edge _ xx).symm⟩)⟩
  have b := card_le_card_of_injOn f map (h.restrict inc).inj
  have raw : X ⊆ Y ∪ neighbors G R S := by
    intro x hx
    by_cases m : x ∈ neighbors G R S
    · exact mem_union_right _ m
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,m⟩)
  have c := (card_le_card raw).trans (card_union_le _ _)
  have z := card_sdiff_add_card_eq_card su
  omega

end Erdos917.Budget
