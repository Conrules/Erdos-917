import Erdos917.BudgetWindow

/-!
# Changes in the sets of vertices with independent opposite neighborhoods
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q C : Finset V} {d r i j : ℕ} {f g : V → V}

theorem quiet_subset (G : SimpleGraph V) (B : Finset V) (inc : C ⊆ A) :
    quiet G B A ⊆ quiet G B C := by
  intro z hz
  obtain ⟨m,h⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨m,?_⟩
  rintro ⟨x,hx,y,hy,e,u,v⟩
  exact h ⟨x,inc hx,y,inc hy,e,u,v⟩

theorem quiet_take (G : SimpleGraph V) (A B C : Finset V) :
    (quiet G A B).card ≤ (quiet G (A \ C) B).card + C.card := by
  have sub : quiet G A B ⊆ quiet G (A \ C) B ∪ C := by
    intro z hz
    obtain ⟨m,h⟩ := mem_filter.mp hz
    by_cases t : z ∈ C
    · exact mem_union_right _ t
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨m,t⟩,h⟩)
  exact (card_le_card sub).trans (card_union_le _ _)

theorem quiet_single (G : SimpleGraph V) (A B : Finset V) (x : V) :
    (quiet G A B).card ≤ (quiet G (A.erase x) B).card + 1 := by
  simpa only [sdiff_singleton_eq_erase,card_singleton] using quiet_take G A B {x}

theorem free_quiet_size (G : SimpleGraph V) (A B U : Finset V) (f : V → V) :
    (quiet G A B).card ≤ (freeQuiet G A B U f).card + 2*(A \ U).card := by
  have sub : quiet G A B ⊆ freeQuiet G A B U f ∪ block (A \ U) f := by
    intro z hz
    obtain ⟨m,h⟩ := mem_filter.mp hz
    by_cases zu : z ∈ U
    · by_cases im : z ∈ (A \ U).image f
      · exact mem_union_right _ (mem_union_right _ im)
      exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨zu,im⟩,h⟩)
    exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨m,zu⟩))
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

theorem quiet_pair (G : SimpleGraph V) (B : Finset V) (hx : x ∈ A) (hy : y ∈ A)
    (edge : G.Adj x y) :
    (quiet G B A).card ≤ lackIn G B x + lackIn G B y := by
  let L := B.filter fun z => ¬ G.Adj x z
  let R := B.filter fun z => ¬ G.Adj y z
  have sub : quiet G B A ⊆ L ∪ R := by
    intro z hz
    obtain ⟨m,h⟩ := mem_filter.mp hz
    by_cases xz : G.Adj x z
    · exact mem_union_right _ (mem_filter.mpr ⟨m,fun yz => h ⟨x,hx,y,hy,edge,xz.symm,yz.symm⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨m,xz⟩)
  exact (card_le_card sub).trans (card_union_le _ _)

theorem quiet_batch (h : CoverMatch G A U f) (sub : C ⊆ A \ U) (B : Finset V) :
    C.card * (quiet G B A).card ≤ holes G (block C f) B :=
  paired_cost h sub fun x hx =>
    quiet_pair G B (mem_sdiff.mp hx).1 (h.stable.sub (h.mate x hx)) (h.edge x hx)

end Erdos917.Budget
