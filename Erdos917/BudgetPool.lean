import Erdos917.BudgetDemand

/-!
# The admissible reserves in terms of the size of every matching
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}
    {K L R X Y C : Finset V} {n k t : ℕ}

theorem Pairing.size (h : Pairing G X U f) : X.card ≤ U.card :=
  card_le_card_of_injOn f (fun x m => h.into x m) h.inj

theorem Pairing.empty (G : SimpleGraph V) (U : Finset V) : Pairing G ∅ U id :=
  ⟨by simp,by simp,fun _ _ _ _ eq => eq⟩

variable [Fintype V]

noncomputable def pool (G : SimpleGraph V) (a : V) (A U : Finset V) (d r i : ℕ) :=
  univ.filter fun p => p ∈ A \ U ∨
    (p ∉ A ∧ p ≠ a ∧ ¬G.Adj a p ∧ Low G A p d 1 (allowanceAt d r (A \ U).card i))

theorem pool_iff : p ∈ pool G a A U d r i ↔ p ∈ A \ U ∨
    (p ∉ A ∧ p ≠ a ∧ ¬G.Adj a p ∧ Low G A p d 1 (allowanceAt d r (A \ U).card i)) := by
  rw [pool,mem_filter,and_iff_right (mem_univ _)]

theorem pool_internal : A \ U ⊆ pool G a A U d r i :=
  fun _ m => pool_iff.mpr (.inl m)

/-- The matching number into U, plus i, is at most the shore size.
The reserve must include the internal cover. -/
structure Admissible (G : SimpleGraph V) (a : V) (A U : Finset V) (d r i : ℕ) : Prop where
  floor : (A \ U).card ≤ i
  limit : ∀ X ⊆ pool G a A U d r i, ∀ f : V → V, Pairing G X U f → i + X.card ≤ A.card

theorem Admissible.le (l : Admissible G a A U d r i) : i ≤ A.card := by
  simpa using l.limit ∅ (empty_subset _) id (Pairing.empty G U)

theorem Admissible.cap (l : Admissible G a A U d r i) (m : CoverMatch G A U f) :
    i ≤ U.card := by
  have b := l.limit _ pool_internal f (pairing_cover m)
  have c := card_sdiff_add_card_eq_card m.stable.sub
  omega

theorem at_floor (G : SimpleGraph V) (a : V) (d r : ℕ) (sub : U ⊆ A) :
    Admissible G a A U d r (A \ U).card := by
  refine ⟨le_refl _,?_⟩
  intro X _ f h
  exact (Nat.add_le_add_left h.size _).trans_eq (card_sdiff_add_card_eq_card sub)

theorem CoverSupply.admissible (l : CoverSupply G a A U S P d r i) :
    Admissible G a A U d r i := by
  refine ⟨l.floor,?_⟩
  intro X sub f matchX
  have small : neighbors G (pool G a A U d r i) S ⊆ P := by
    intro p hp
    obtain ⟨m,x,hx,e⟩ := neighbors_iff.mp hp
    rcases pool_iff.mp m with inn|⟨_,_,ap,low⟩
    · have pa := (mem_sdiff.mp inn).1
      exact l.cover p (l.miss _ pa) ⟨x,hx,e⟩ (.inl pa)
    · exact l.cover p ap ⟨x,hx,e⟩ (.inr low)
  have k := matchX.demand sub (le_refl _) S l.sub
  have c := l.count
  have b := card_le_card small
  have s := card_sdiff_add_card_eq_card l.stable.sub
  omega

end Erdos917.Budget
