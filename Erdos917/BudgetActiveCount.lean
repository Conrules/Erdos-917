import Erdos917.BudgetActive

/-!
# How many private witnesses can lie outside a shore
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q C : Finset V} {d r i j : ℕ} {f g : V → V}
    {X Y : Finset V}

noncomputable def expensive (G : SimpleGraph V) (A X : Finset V) (t : ℕ) : Finset V :=
  X.filter fun p => t ≤ lackIn G A p + 1

theorem private_injection (stable : MaxStable G A U)
    (ma : ∀ z ∈ A, ¬G.Adj a z) (sub : C ⊆ A) (out : OuterSet G a A X)
    (ind : ∀ x ∈ C, ∀ y ∈ C, ¬G.Adj x y)
    (pr : ∀ x ∈ C, ∃ p, ¬ G.Adj a p ∧ PrivateEntry G C x p) :
    C.card ≤ (A \ U).card + (expensive G A X C.card).card := by
  let R := (A \ U) ∪ expensive G A X C.card
  have pick (x : V) (hx : x ∈ C) :
      ∃ p ∈ R, (p = x ∨ (p ∉ C ∧ PrivateEntry G C x p)) := by
    by_cases xu : x ∈ U
    · obtain ⟨p,no,ent⟩ := pr x hx
      have off : p ∉ C := fun cp => ind x hx p cp ent.1
      refine ⟨p,?_,Or.inr ⟨off,ent⟩⟩
      by_cases pa : p ∈ A
      · exact mem_union_left _ (mem_sdiff.mpr ⟨pa,fun pu => stable.ind x xu p pu ent.1⟩)
      have ne : p ≠ a := fun e => ma x (sub hx) (e ▸ ent.1.symm)
      exact mem_union_right _ (mem_filter.mpr ⟨out _ pa ne no,ent.misses sub⟩)
    exact ⟨x,mem_union_left _ (mem_sdiff.mpr ⟨sub hx,xu⟩),Or.inl rfl⟩
  choose f hf use using fun x : C => pick x x.property
  have inj : Function.Injective f := by
    intro x y eq
    have h := use x
    rw [eq] at h
    apply Subtype.ext
    rcases h with a|⟨n,p⟩ <;> rcases use y with b|⟨m,q⟩
    · exact a.symm.trans b
    · exact (m (a.symm ▸ x.property)).elim
    · exact (n (b.symm ▸ y.property)).elim
    · exact q.2 _ x.property p.1
  have raw := Fintype.card_le_of_injective (fun x => (⟨f x,hf x⟩ : R))
    (fun _ _ e => inj (congrArg Subtype.val e))
  rw [Fintype.card_coe,Fintype.card_coe] at raw
  exact raw.trans (card_union_le _ _)

theorem expensive_cost (G : SimpleGraph V) (A X : Finset V) (t : ℕ) :
    (expensive G A X t).card * (t-1) ≤ holes G X A := by
  have val (p : V) (m : p ∈ expensive G A X t) : t-1 ≤ lackIn G A p :=
    Nat.sub_le_iff_le_add.mpr (mem_filter.mp m).2
  have raw := sum_le_sum val
  rw [sum_const,smul_eq_mul] at raw
  exact raw.trans (holes_mono (le_refl G) (filter_subset _ _) (Subset.refl A))

end Erdos917.Budget
