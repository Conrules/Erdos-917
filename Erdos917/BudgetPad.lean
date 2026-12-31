import Erdos917.BudgetDemand

/-!
# Adding dummy partners for optional left endpoints
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}
    {K L R X Y C : Finset V} {n k t : ℕ}

noncomputable def options (G : SimpleGraph V) (U K : Finset V) (t : ℕ) (x : V) :=
  (U.filter (G.Adj x)).disjSum (if x ∈ K then ∅ else range t)

theorem real_option : Sum.inl y ∈ options G U K t x ↔ y ∈ U ∧ G.Adj x y := by
  rw [options,inl_mem_disjSum,mem_filter]

theorem extra_option {z : ℕ} :
    Sum.inr z ∈ options G U K t x ↔ x ∉ K ∧ z < t := by
  by_cases m : x ∈ K <;> simp [options,m]

theorem all_real (G : SimpleGraph V) (U K C : Finset V) (t : ℕ) :
    (neighbors G U C).disjSum (∅ : Finset ℕ) ⊆ C.biUnion (options G U K t) := by
  rintro (y | z) h
  · obtain ⟨m,x,hx,e⟩ := neighbors_iff.mp (inl_mem_disjSum.mp h)
    exact mem_biUnion.mpr ⟨x,hx,real_option.mpr ⟨m,e⟩⟩
  · exact (notMem_empty _ (inr_mem_disjSum.mp h)).elim

theorem all_extra (G : SimpleGraph V) (U : Finset V) (t : ℕ) (out : ¬C ⊆ K) :
    (neighbors G U C).disjSum (range t) ⊆ C.biUnion (options G U K t) := by
  obtain ⟨x,hx,xk⟩ := not_subset.mp out
  rintro (y | z) h
  · exact all_real G U K C t (inl_mem_disjSum.mpr (inl_mem_disjSum.mp h))
  · exact mem_biUnion.mpr ⟨x,hx,extra_option.mpr ⟨xk,mem_range.mp (inr_mem_disjSum.mp h)⟩⟩

theorem Demand.options (h : Demand G R U n) (fix : Pairing G K U f) (sub : C ⊆ R) :
    C.card ≤ (C.biUnion (Budget.options G U K (R.card-n))).card := by
  by_cases ck : C ⊆ K
  · have a := card_le_card (all_real G U K C (R.card-n))
    rw [card_disjSum,card_empty,Nat.add_zero] at a
    exact (fix.hall ck).trans a
  · have a := card_le_card (all_extra G U (R.card-n) ck)
    rw [card_disjSum,card_range] at a
    have b := h.left sub
    omega

theorem choose_injective {Z : Type*} [DecidableEq Z] (R : Finset V) (t : V → Finset Z)
    (dflt : V → Z) (hall : ∀ C ⊆ R, C.card ≤ (C.biUnion t).card) :
    ∃ g : V → Z, Set.InjOn g (↑R : Set V) ∧ ∀ x ∈ R, g x ∈ t x := by
  let v (x : R) := t x.val
  have test (s : Finset R) : s.card ≤ (s.biUnion v).card := by
    let C := s.image Subtype.val
    have incl : C ⊆ R := by
      intro u hu
      obtain ⟨p,_,rfl⟩ := mem_image.mp hu
      exact p.property
    have eq : C.card = s.card := card_image_of_injective _ Subtype.val_injective
    rw [← eq]
    refine (hall C incl).trans (card_le_card ?_)
    intro y hy
    obtain ⟨x,hx,ok⟩ := mem_biUnion.mp hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨z,hz,ok⟩
  obtain ⟨g,inj,ok⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' v).mp test
  let m (x : V) := if hx : x ∈ R then g ⟨x,hx⟩ else dflt x
  have eq (x) (hx : x ∈ R) : m x = g ⟨x,hx⟩ := dif_pos hx
  refine ⟨m,?_,?_⟩
  · intro x hx y hy e
    rw [eq _ hx,eq _ hy] at e
    exact congrArg Subtype.val (inj e)
  · intro x hx
    rw [eq _ hx]
    exact ok ⟨x,hx⟩

end Erdos917.Budget
