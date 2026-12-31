import Erdos917.BudgetQuietSize

/-!
# External private neighbors of vertices seeing an opposite edge
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q C : Finset V} {d r i j : ℕ} {f g : V → V}
    {X Y : Finset V}

noncomputable def activeRows (G : SimpleGraph V) (A B : Finset V) : Finset V :=
  A.filter (SeesEdge G B)

theorem active_partition (G : SimpleGraph V) (A B : Finset V) :
    (activeRows G A B).card + (quiet G A B).card = A.card :=
  card_filter_add_card_filter_not (SeesEdge G B)

/-- It suffices to have a set containing the possible external witnesses. -/
def OuterSet (G : SimpleGraph V) (a : V) (A X : Finset V) : Prop :=
  ∀ z, z ∉ A → z ≠ a → ¬ G.Adj a z → z ∈ X

def PrivateEntry (G : SimpleGraph V) (C : Finset V) (x p : V) : Prop :=
  G.Adj x p ∧ ∀ y ∈ C, G.Adj y p → y = x

theorem PrivateEntry.misses (entry : PrivateEntry G C x p) (sub : C ⊆ A) :
    C.card ≤ lackIn G A p + 1 := by
  let M := A.filter fun y => ¬G.Adj p y
  have cover : C ⊆ M ∪ {x} := by
    intro y hy
    by_cases e : G.Adj p y
    · exact mem_union_right _ (mem_singleton.mpr (entry.2 y hy e.symm))
    exact mem_union_left _ (mem_filter.mpr ⟨sub hy,e⟩)
  refine (card_le_card cover).trans ((card_union_le _ _).trans ?_)
  rw [card_singleton]
  exact le_rfl

theorem active_private (an : Anchors F a b c A B) (crit : EdgeCritical G 5)
    (le : F ≤ G) (nar : Narrow G F) (hx : x ∈ activeRows G A B) :
    ∃ p, ¬G.Adj a p ∧ PrivateEntry G (activeRows G A B) x p := by
  obtain ⟨p,off,adj,only⟩ := private_miss an crit le nar (mem_filter.mp hx).1
  exact ⟨p,off,adj,fun y hy => only y (mem_filter.mp hy).1 (mem_filter.mp hy).2⟩

theorem active_stable (an : Anchors F a b c A B) (crit : EdgeCritical G 5)
    (le : F ≤ G) (nar : Narrow G F) (stable : MaxStable G A U)
    (many : (A \ U).card + 1 < (activeRows G A B).card)
    (hx : x ∈ activeRows G A B) (hy : y ∈ activeRows G A B) : ¬G.Adj x y := by
  obtain ⟨xa,sx⟩ := mem_filter.mp hx
  obtain ⟨ya,sy⟩ := mem_filter.mp hy
  by_cases big : 3 ≤ A.card
  · exact an.active_independent crit le nar big xa ya sx sy
  have ct := card_le_card (show activeRows G A B ⊆ A from filter_subset _ _)
  have eq : A \ U = ∅ := card_eq_zero.mp (by omega)
  have sub : A ⊆ U := sdiff_eq_empty_iff_subset.mp eq
  exact stable.ind _ (sub xa) _ (sub ya)

end Erdos917.Budget
