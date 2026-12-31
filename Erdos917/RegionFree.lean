import Erdos917.RegionDye

/-!
# Maximum sets of bounded internal degree
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}

def Sparse (G : SimpleGraph V) (A : Finset V) (k : ℕ) : Prop :=
  ∀ x ∈ A, (nbr G A x).card ≤ k

structure Largest (G : SimpleGraph V) (U A : Finset V) (d : ℕ) : Prop where
  sub : A ⊆ U
  sparse : Sparse G A (2*d)
  max : ∀ B ⊆ U, Sparse G B (2*d) → B.card ≤ A.card

theorem largest_exists (G : SimpleGraph V) (U : Finset V) (d : ℕ) :
    ∃ A, Largest G U A d := by
  let F := U.powerset.filter fun A => Sparse G A (2*d)
  have zero : ∅ ∈ F := mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _),fun x m => (notMem_empty x m).elim⟩
  obtain ⟨A,m,h⟩ := exists_max_image F Finset.card ⟨_,zero⟩
  obtain ⟨s,b⟩ := mem_filter.mp m
  exact ⟨A,mem_powerset.mp s,b,fun B sb hb => h B
    (mem_filter.mpr ⟨mem_powerset.mpr sb,hb⟩)⟩

theorem Largest.vertex (p : Largest G U A d) (sub : B ⊆ U) (big : A.card < B.card) :
    ∃ x ∈ B, 2*d < (nbr G B x).card := by
  by_contra! no
  exact big.not_ge (p.max B sub no)

theorem Largest.edge (p : Largest G U A d) (sub : B ⊆ U) (big : A.card < B.card) :
    ∃ x ∈ B, ∃ y ∈ B, G.Adj x y := by
  obtain ⟨x,xm,h⟩ := p.vertex sub big
  obtain ⟨y,m⟩ := card_pos.mp (show 0 < (nbr G B x).card by omega)
  exact ⟨x,xm,y,(mem_nbr.mp m).1,(mem_nbr.mp m).2.symm⟩

theorem Largest.free (p : Largest G U A d) (sub : B ⊆ U) (free : FreePart G B) :
    B.card ≤ A.card := by
  by_contra! bad
  obtain ⟨x,xm,y,ym,xy⟩ := p.edge sub bad
  exact free x xm y ym xy

theorem Largest.single (p : Largest G U A d) (h : U.Nonempty) : A.Nonempty := by
  obtain ⟨x,xm⟩ := h
  have l := p.free (singleton_subset_iff.mpr xm) (by
    intro u um v vm
    rw [mem_singleton.mp um,mem_singleton.mp vm]
    exact fun a => a.ne rfl)
  exact card_pos.mp (by simpa using l)

end Erdos917.Region
