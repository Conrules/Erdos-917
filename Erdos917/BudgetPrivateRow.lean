import Erdos917.BudgetActiveCount

/-!
# Private witnesses in the nonneighbors of any specified active row
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q C : Finset V} {d r i j : ℕ} {f g : V → V}
    {X Y : Finset V}
    {z : V}

theorem private_row (le : F ≤ G) (stable : MaxStable G A U)
    (ma : ∀ t ∈ A, ¬G.Adj a t) (sub : C ⊆ A) (out : OuterSet G a A X)
    (ind : ∀ x ∈ C, ∀ y ∈ C, ¬G.Adj x y)
    (pr : ∀ x ∈ C, ∃ p, ¬ G.Adj a p ∧ PrivateEntry G C x p)
    (hz : z ∈ C) :
    C.card ≤ lackIn F (A \ U) z + lackIn F X z + 1 := by
  let T := C.erase z
  let K := (A \ U).filter fun p => ¬F.Adj z p
  let Y := X.filter fun p => ¬F.Adj z p
  have pick (x : V) (hx : x ∈ T) :
      ∃ p ∈ K ∪ Y, (p = x ∨ (p ∉ C ∧ PrivateEntry G C x p)) := by
    obtain ⟨ne,m⟩ := mem_erase.mp hx
    by_cases xu : x ∈ U
    · obtain ⟨p,no,ent⟩ := pr x m
      have off : p ∉ C := fun cp => ind x m p cp ent.1
      have zp : ¬F.Adj z p := fun adj => ne (ent.2 z hz (le adj)).symm
      refine ⟨p,?_,Or.inr ⟨off,ent⟩⟩
      by_cases pa : p ∈ A
      · exact mem_union_left _ (mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨pa,fun pu => stable.ind x xu p pu ent.1⟩,zp⟩)
      have na : p ≠ a := fun e => ma x (sub m) (e ▸ ent.1.symm)
      exact mem_union_right _ (mem_filter.mpr ⟨out _ pa na no,zp⟩)
    exact ⟨x,mem_union_left _ (mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨sub m,xu⟩,fun e => ind z hz x m (le e)⟩),Or.inl rfl⟩
  choose f hf use using fun x : T => pick x x.property
  have belongs (x : T) : x.val ∈ C := (mem_erase.mp x.property).2
  have inj : Function.Injective f := by
    intro x y eq
    have h := use x
    rw [eq] at h
    apply Subtype.ext
    rcases h with a|⟨n,p⟩ <;> rcases use y with b|⟨m,q⟩
    · exact a.symm.trans b
    · exact (m (a.symm ▸ belongs x)).elim
    · exact (n (b.symm ▸ belongs y)).elim
    · exact q.2 _ (belongs x) p.1
  have raw := Fintype.card_le_of_injective (fun x => (⟨f x,hf x⟩ : ↥(K ∪ Y)))
    (fun _ _ e => inj (congrArg Subtype.val e))
  rw [Fintype.card_coe,Fintype.card_coe] at raw
  have size : T.card+1 = C.card := card_erase_add_one hz
  rw [←size]
  exact Nat.add_le_add_right (raw.trans (card_union_le _ _)) 1

theorem active_row (an : Anchors F a b c A B) (crit : EdgeCritical G 5)
    (le : F ≤ G) (nar : Narrow G F) (stable : MaxStable G A U)
    (ma : ∀ t ∈ A, ¬G.Adj a t) (out : OuterSet G a A X)
    (big : 3 ≤ A.card) (hz : z ∈ activeRows G A B) :
    (activeRows G A B).card ≤ lackIn F (A \ U) z + lackIn F X z + 1 := by
  apply private_row le stable ma (filter_subset _ _) out _ (fun _ hx => active_private an crit le nar hx) hz
  intro u hu v hv
  obtain ⟨ua,actu⟩ := mem_filter.mp hu
  obtain ⟨va,actv⟩ := mem_filter.mp hv
  exact an.active_independent crit le nar big ua va actu actv

end Erdos917.Budget
