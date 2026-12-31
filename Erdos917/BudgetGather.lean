import Erdos917.BudgetPrivate

/-!
# An independent set with private neighbors for its tested vertices
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}
    {C : Finset V}

/-- A vertex of C either represents itself or is represented outside C.
Outside representatives in U are chosen mates. Those outside U are private. -/
def Represents (G : SimpleGraph V) (A U C : Finset V) (f : V → V) (x p : V) : Prop :=
  p = x ∨ (p ∉ C ∧ ((p ∈ U ∧ x ∈ A \ U ∧ f x = p) ∨
    (p ∉ U ∧ G.Adj x p ∧ ∀ y ∈ C, G.Adj y p → y = x)))

theorem Represents.unique (h : CoverMatch G A U f) (hx : x ∈ C) (hy : y ∈ C)
    (u : Represents G A U C f x p) (v : Represents G A U C f y p) : x = y := by
  rcases u with rfl|⟨n,u⟩
  · exact v.elim id (fun t => (t.1 hx).elim)
  rcases v with rfl|⟨_,v⟩
  · exact (n hy).elim
  rcases u with ⟨m,xk,fx⟩|⟨nu,xp,_⟩ <;> rcases v with ⟨k,yk,fy⟩|⟨nv,_,uni⟩
  · exact h.inj xk yk (fx.trans fy.symm)
  · exact (nv m).elim
  · exact (nu k).elim
  · exact uni _ hx xp

theorem CoverSupply.represent (l : CoverSupply G a A U S P d r i)
    (h : CoverMatch G A U f) (sub : C ⊆ A)
    (ind : ∀ x ∈ C, ∀ y ∈ C, ¬G.Adj x y)
    (priv : ∀ x ∈ C, x ∈ S → ∃ p ∈ P, G.Adj x p ∧ ∀ y ∈ C, G.Adj y p → y = x)
    (hx : x ∈ C) : ∃ p ∈ P ∪ (U \ S), Represents G A U C f x p := by
  by_cases xu : x ∈ U
  · by_cases xs : x ∈ S
    · obtain ⟨p,hp,xp,unique⟩ := priv x hx xs
      exact ⟨p,mem_union_left _ hp,.inr ⟨fun t => ind _ hx _ t xp,
        .inr ⟨fun hu => l.stable.ind _ xu _ hu xp,xp,unique⟩⟩⟩
    exact ⟨x,mem_union_right _ (mem_sdiff.mpr ⟨xu,xs⟩),.inl rfl⟩
  have xk : x ∈ A \ U := mem_sdiff.mpr ⟨sub hx,xu⟩
  by_cases fs : f x ∈ S
  · exact ⟨x,mem_union_left _ (l.internal h xk fs),.inl rfl⟩
  have fu := h.mate _ xk
  exact ⟨f x,mem_union_right _ (mem_sdiff.mpr ⟨fu,fs⟩),
    .inr ⟨fun t => ind _ hx _ t (h.edge _ xk),.inl ⟨fu,xk,rfl⟩⟩⟩

theorem CoverSupply.gather (l : CoverSupply G a A U S P d r i)
    (h : CoverMatch G A U f) (sub : C ⊆ A)
    (ind : ∀ x ∈ C, ∀ y ∈ C, ¬G.Adj x y)
    (priv : ∀ x ∈ C, x ∈ S → ∃ p ∈ P, G.Adj x p ∧ ∀ y ∈ C, G.Adj y p → y = x) :
    i ≤ (A \ C).card := by
  choose g mem hz using fun x : C => l.represent h sub ind priv x.property
  have inj : Function.Injective g := by
    intro x y eq
    have v := hz x
    rw [eq] at v
    exact Subtype.ext (Represents.unique h x.property y.property v (hz y))
  have size := Fintype.card_le_of_injective
    (fun x => (⟨g x,mem x⟩ : ↥(P ∪ (U \ S) : Finset V)))
    (fun x y e => inj (congrArg Subtype.val e))
  rw [Fintype.card_coe,Fintype.card_coe] at size
  have r1 := size.trans (card_union_le _ _)
  have r2 := card_sdiff_add_card_eq_card l.sub
  have r3 := card_sdiff_add_card_eq_card l.stable.sub
  have r4 := card_sdiff_add_card_eq_card sub
  have r5 := l.count
  omega

end Erdos917.Budget
