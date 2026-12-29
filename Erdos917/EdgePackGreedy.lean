import Erdos917.EdgePackCells

/-!
# A maximal packing of edge-disjoint induced matchings
-/

namespace Erdos917.EdgePack
open SimpleGraph Finset
open scoped Classical

open Avoiding TraceFit Rooted EdgeRows Reuse

variable {V : Type*} {G : SimpleGraph V} {X Y : Finset V}
  {A : V → V → Prop} {Z : Finset (V × V)} {m k t : ℕ}


/-- Both orientations go into the used set. The matching test is always in G. -/
inductive Packed (G : SimpleGraph V) (A : V → V → Prop) (m : ℕ) :
    ℕ → Finset (V × V) → Prop where
  | empty : Packed G A m 0 ∅
  | add {l : ℕ} {S : Finset (V × V)} (prior : Packed G A m l S)
      {f g : Fin (m+1) → V} (mat : InducedMatching G f g)
      (ok : ∀ j, A (f j) (g j) ∧ (f j,g j) ∉ S ∧ (g j,f j) ∉ S) :
      Packed G A m (l+1) ((S ∪ univ.image fun j => (f j,g j)) ∪
        univ.image fun j => (g j,f j))

theorem Packed.size {l : ℕ} (p : Packed G A m l Z) : Z.card ≤ 2*(m+1)*l := by
  induction p with
  | empty => simp
  | @add l S _ f g _ _ ih =>
    have b (u : Fin (m+1) → V × V) : (univ.image u).card ≤ m+1 := by
      simpa using card_image_le (s:=univ) (f:=u)
    let L := univ.image fun j => (f j,g j)
    let R := univ.image fun j => (g j,f j)
    apply (card_union_le (S ∪ L) R).trans
    have l1 : L.card ≤ m+1 := b _
    have l2 : R.card ≤ m+1 := b _
    have q := card_union_le S L
    rw [Nat.mul_succ]
    omega

def free (A : V → V → Prop) (Z : Finset (V × V)) (x p : V) : Prop :=
  A x p ∧ (x,p) ∉ Z ∧ (p,x) ∉ Z

theorem maximal [Fintype V] (G : SimpleGraph V) (A : V → V → Prop) (m : ℕ) :
    ∃ l Z, Packed G A m l Z ∧ Cap G (free A Z) m := by
  let B := (univ : Finset (V × V)).powerset.filter fun S => ∃ l, Packed G A m l S
  have mem {S : Finset (V × V)} {l : ℕ} (p : Packed G A m l S) : S ∈ B :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ S),l,p⟩
  obtain ⟨S,hS,best⟩ := exists_max_image B card ⟨∅,mem .empty⟩
  obtain ⟨l,pack⟩ := (mem_filter.mp hS).2
  refine ⟨l,S,pack,?_⟩
  intro i f g mat avail
  by_contra! large
  let e := Fin.castLEEmb (show m+1 ≤ i from large)
  let u := f ∘ e
  let v := g ∘ e
  have fresh (j : Fin (m+1)) : A (u j) (v j) ∧ (u j,v j) ∉ S ∧ (v j,u j) ∉ S :=
    avail (e j)
  have p : InducedMatching G u v :=
    ⟨fun i j => mat.left _ _,fun i j => mat.right _ _,
      fun i j => (mat.cross _ _).trans e.injective.eq_iff⟩
  let T := (S ∪ univ.image fun j => (u j,v j)) ∪ univ.image fun j => (v j,u j)
  have cap : T.card ≤ S.card := best T (mem (.add pack p fresh))
  have eq : S = T := eq_of_subset_of_card_le (subset_union_left.trans subset_union_left) cap
  let j : Fin (m+1) := ⟨0,by omega⟩
  apply (fresh j).2.1
  rw [eq]
  exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ j)))

end Erdos917.EdgePack
