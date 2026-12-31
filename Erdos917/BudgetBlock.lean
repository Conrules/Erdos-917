import Erdos917.BudgetTight

/-!
# Removing a closed family of matched edges
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}
    {C : Finset V}

noncomputable def block (C : Finset V) (f : V → V) := C ∪ C.image f

theorem Tight.key (t : Tight G A U f C) (h : CoverMatch G A U f) :
    (A \ block C f) \ (U \ C.image f) = (A \ U) \ C := by
  ext z
  constructor
  · intro hz
    obtain ⟨m,n⟩ := mem_sdiff.mp hz
    obtain ⟨za,off⟩ := mem_sdiff.mp m
    have nc : z ∉ C := fun mem => off (mem_union_left _ mem)
    have nf : z ∉ C.image f := fun mem => off (mem_union_right _ mem)
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨za,fun zu => n (mem_sdiff.mpr ⟨zu,nf⟩)⟩,nc⟩
  · intro hz
    obtain ⟨zk,nc⟩ := mem_sdiff.mp hz
    obtain ⟨za,nu⟩ := mem_sdiff.mp zk
    have nb : z ∉ block C f := by
      intro m
      rcases mem_union.mp m with c|e
      · exact nc c
      obtain ⟨p,hp,rfl⟩ := mem_image.mp e
      exact nu (h.mate _ (t.sub hp))
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨za,nb⟩,fun p => nu (mem_sdiff.mp p).1⟩

theorem Tight.trim_match (t : Tight G A U f C) (h : CoverMatch G A U f) :
    CoverMatch G (A \ block C f) (U \ C.image f) f := by
  apply of_injection
  · intro z hz
    obtain ⟨zu,nf⟩ := mem_sdiff.mp hz
    refine mem_sdiff.mpr ⟨h.stable.sub zu,?_⟩
    intro e
    exact (mem_union.mp e).elim (fun m => (mem_sdiff.mp (t.sub m)).2 zu) nf
  · exact fun x hx y hy => h.stable.ind _ (mem_sdiff.mp hx).1 _ (mem_sdiff.mp hy).1
  · rw [t.key h]
    intro z hz
    obtain ⟨zk,nc⟩ := mem_sdiff.mp hz
    refine mem_sdiff.mpr ⟨h.mate _ zk,?_⟩
    intro m
    obtain ⟨w,hw,eq⟩ := mem_image.mp m
    exact nc ((h.inj (t.sub hw) zk eq) ▸ hw)
  · rw [t.key h]
    exact fun _ hz => h.edge _ (mem_sdiff.mp hz).1
  · rw [t.key h]
    exact fun _ hx _ hy => h.inj (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1

theorem Tight.size (t : Tight G A U f C) (h : CoverMatch G A U f) :
    (block C f).card = C.card+C.card := by
  have inj : Set.InjOn f (↑C : Set V) := fun _ hx _ hy => h.inj (t.sub hx) (t.sub hy)
  unfold block
  rw [card_union_of_disjoint (paired_disjoint h t.sub),card_image_iff.mpr inj]

theorem Tight.remain (t : Tight G A U f C) (h : CoverMatch G A U f) :
    ((A \ block C f) \ (U \ C.image f)).card + C.card = (A \ U).card := by
  rw [t.key h]
  exact card_sdiff_add_card_eq_card t.sub

end Erdos917.Budget
