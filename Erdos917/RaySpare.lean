import Erdos917.RayForced

/-!
# An extra outside set forced by vertices of the spare color
-/

namespace Erdos917.Ray
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q u a b c d : V} {i j k l : Fin 4} {f g : V → Fin 5}
    {D X Y R W H S P : Finset V}
    {σ : V → V → Fin 5} {T : V → Finset (Fin 4)} {Z : Finset V}

/-- A vertex seeing the three other anchors and the deletion target
must have the spare color. -/
theorem Pocket.spare (b : Pocket G F v i k Y) (s : Star G F v k)
    (h : Paint G v k u f) (ed : F.Adj (v k) u) (out : u ∉ Set.range v)
    (m : y ∈ Y) (adj : G.Adj y u) : f y = Fin.last 4 := by
  have ext : Outside F (v k) y :=
    ⟨fun eq => (b.test _ m).2 ⟨k,eq.symm⟩,fun e => b.miss _ m (s.sub e)⟩
  refine h.spare s ed ext adj ?_
  rintro ⟨j,n,r⟩
  exact mem_labels.mp (mem_erase.mp (h.free out n r)).2 (b.sees _ m j n)

/-- The contact set need not be a matching. Each vertex in this
set can use its own neighbor in Y adjacent to the target. -/
structure Contacts (G F : SimpleGraph V) (a u : V) (Y Z : Finset V) : Prop where
  outer : ∀ z ∈ Z, Outside F a z
  access : ∀ z ∈ Z, ∃ y ∈ Y, G.Adj y u ∧ G.Adj z y

theorem Contacts.covered [Fintype V] (r : Contacts G F (v k) u Y Z)
    (b : Pocket G F v i k Y) (s : Star G F v k)
    (h : Paint G v k u f) (ed : F.Adj (v k) u) (out : u ∉ Set.range v) :
    Z ⊆ exterior F v k f ∪ commonMiss G F (v k) u := by
  intro z zm
  have ext := r.outer _ zm
  by_cases adj : G.Adj z u
  · obtain ⟨y,m,a,e⟩ := r.access _ zm
    refine mem_union_left _ (mem_exterior.mpr ⟨ext.2,?_⟩)
    by_contra no
    exact h.proper.validAt ⟨ext.1,adj.ne⟩ e
      ((h.spare s ed ext adj no).trans (b.spare s h ed out m a).symm)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,ext,adj⟩)

theorem Pocket.avoiding (b : Pocket G F v i k Y) (t : Star G F v i)
    (many : 3 ≤ Y.card) (rep : ∀ z ∈ Z, Twice G (fun y => y ∈ Y) z) :
    ∃ p : Y → V, Family G F (v k) (fun y : Y => y.val) p ∧
      ∀ y : Y, y.val ∉ Z ∧ p y ∉ Z := by
  choose p h using fun y : Y => b.private_neighbor t y.property
  refine ⟨p,⟨Subtype.val_injective,?_,?_,fun y => (h y).1,?_,fun y => (h y).2.1⟩,?_⟩
  · intro a c eq
    exact Subtype.ext ((h c).2.2 _ a.property (eq ▸ (h a).1))
  · intro a c eq
    exact b.stable t many c.property a.property (eq.symm ▸ (h c).1)
  · intro y
    exact ⟨fun e => (b.test _ y.property).2 ⟨k,e.symm⟩,
      fun a => b.miss _ y.property (t.sub a)⟩
  · intro y
    constructor
    · intro m
      obtain ⟨z,n,e,_⟩ := (rep _ m).avoid y.val
      exact b.stable t many y.property n e
    · intro m
      obtain ⟨z,n,e,d⟩ := (rep _ m).avoid y.val
      exact d ((h y).2.2 _ n e.symm)

end Erdos917.Ray
