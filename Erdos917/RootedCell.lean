import Erdos917.RootedPalette

/-!
# Extracting an induced matching with one side in a prescribed link
-/

namespace Erdos917.Rooted
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {v a x : V}

def Anchored (G : SimpleGraph V) (S : Finset V) (m : ℕ) : Prop :=
  ∃ f g : Fin m → V, InducedMatching G f g ∧ ∀ i, f i ∈ S

theorem anchored_zero (G : SimpleGraph V) (S : Finset V) : Anchored G S 0 :=
  ⟨Fin.elim0,Fin.elim0,⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,
    fun i => Fin.elim0 i⟩,fun i => Fin.elim0 i⟩

theorem matching_cell {D : Type*} [Fintype D] {f g : D → V} {c : V → Fin 5}
    (ok : ProperOff G v x c) (fv : ∀ i, f i ≠ v) (gv : ∀ i, g i ≠ v)
    (sub : ∀ i, f i ∈ S) (cross : ∀ i j, G.Adj (f i) (g j) ↔ i = j)
    (ca : c v ≠ c a) (avoid : ∀ i, c (f i) ≠ c v ∧ c (f i) ≠ c a) :
    ∃ m, Anchored G S m ∧ Fintype.card D ≤ 12*m := by
  let p := fun i => (c (f i),c (g i))
  have pal (u : D) : p u ∈ palette (c v) (c a) :=
    mem_filter.mpr ⟨mem_univ _,(avoid u).1,(avoid u).2,
      off_root ok (fv u) (gv u) ((cross u u).mpr rfl)⟩
  obtain ⟨T,sz,same⟩ := largest_cell ca p pal
  let e := (Fintype.equivFin T).symm
  let t := fun i => (e i).val
  have eq (i j) : p (t i) = p (t j) := same _ (e i).property _ (e j).property
  have inj : Function.Injective t := Subtype.val_injective.comp e.injective
  refine ⟨Fintype.card T,⟨f ∘ t,g ∘ t,?_,fun i => sub (t i)⟩,by simpa using sz⟩
  refine ⟨fun i j adj => off_root ok (fv _) (fv _) adj (congrArg Prod.fst (eq i j)),
    fun i j adj => off_root ok (gv _) (gv _) adj (congrArg Prod.snd (eq i j)),?_⟩
  exact fun i j => (cross (t i) (t j)).trans inj.eq_iff

end Erdos917.Rooted
