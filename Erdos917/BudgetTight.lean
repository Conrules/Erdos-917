import Erdos917.BudgetHall
import Erdos917.BudgetPairs

/-!
# The tight subset produced when one deletion prevents a matching
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}
    {C : Finset V}

structure Tight (G : SimpleGraph V) (A U : Finset V) (f : V → V) (C : Finset V) : Prop where
  sub : C ⊆ A \ U
  nonempty : C.Nonempty
  closed : ∀ p ∈ C, ∀ u ∈ U, G.Adj p u → u ∈ C.image f

theorem erase_cover (A U : Finset V) (x : V) :
    A.erase x \ U.erase x = (A \ U).erase x := by
  ext z
  by_cases eq : z = x <;> simp [eq]

theorem Tight.of_short (h : CoverMatch G A U f) (sub : C ⊆ A \ U)
    (short : (neighbors G (U.erase x) C).card < C.card) :
    Tight G A U f C := by
  have incl : C.image f ⊆ neighbors G U C := by
    intro u hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    exact neighbors_iff.mpr ⟨h.mate _ (sub hp),p,hp,h.edge _ (sub hp)⟩
  have back : neighbors G U C ⊆ neighbors G (U.erase x) C ∪ {x} := by
    intro u hu
    obtain ⟨m,w⟩ := neighbors_iff.mp hu
    by_cases ne : u = x
    · exact mem_union_right _ (mem_singleton.mpr ne)
    exact mem_union_left _ (neighbors_iff.mpr ⟨mem_erase.mpr ⟨ne,m⟩,w⟩)
  have cap := (card_le_card back).trans (card_union_le _ _)
  rw [card_singleton] at cap
  have inj : Set.InjOn f (↑C : Set V) := fun _ hx _ hy => h.inj (sub hx) (sub hy)
  have eq : C.image f = neighbors G U C := by
    apply eq_of_subset_of_card_le incl
    rw [card_image_iff.mpr inj]
    omega
  refine ⟨sub,card_pos.mp (by omega),?_⟩
  intro p hp u hu e
  rw [eq]
  exact neighbors_iff.mpr ⟨hu,p,hp,e⟩

theorem repair_or_tight (h : CoverMatch G A U f) (x : V) :
    (∃ m, CoverMatch G (A.erase x) (U.erase x) m) ∨ ∃ C, Tight G A U f C := by
  by_cases hall : ∀ C ⊆ A.erase x \ U.erase x,
      C.card ≤ (neighbors G (U.erase x) C).card
  · refine .inl (hall_match ?_ ?_ hall)
    · intro z hz
      obtain ⟨e,m⟩ := mem_erase.mp hz
      exact mem_erase.mpr ⟨e,h.stable.sub m⟩
    · intro u hu v hv
      exact h.stable.ind u (mem_erase.mp hu).2 v (mem_erase.mp hv).2
  · push Not at hall
    obtain ⟨C,sub,short⟩ := hall
    rw [erase_cover] at sub
    exact .inr ⟨C,Tight.of_short h (Subset.trans sub (erase_subset _ _)) short⟩

end Erdos917.Budget
