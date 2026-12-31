import Erdos917.RegionSpindle
import Erdos917.RegionFree

/-!
# Choosing an extra compatible vertex or an extra compatible edge
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}

noncomputable def available (L : V → V → Prop) (W S : Finset V) :=
  S.filter fun z => ∀ x ∈ W, L x z

theorem mem_available : z ∈ available L W S ↔ z ∈ S ∧ ∀ x ∈ W, L x z :=
  mem_filter

theorem Zone.budget (h : Zone G U L r b d) (sub : W ⊆ U) (su : S ⊆ U) :
    S.card ≤ (available L W S).card + W.card * b := by
  let p := fun z => ∀ x ∈ W, L x z
  have bound : tally S (fun z => ¬p z) ≤ W.card * b := by
    apply tally_any (R := fun x z => ¬L x z)
    · intro z _ a
      by_contra! no
      exact a no
    · intro x m
      exact (tally_mono su (fun _ _ e => e)).trans (h.few x (sub m))
  have cnt := tally_split S p
  have he : tally S p = (available L W S).card := by
    unfold tally available
    congr 1
    ext z
    simp [p]
  omega

theorem Zone.add (h : Zone G U L r b d) (ok : Compatible L W) (xm : x ∈ U)
    (cx : ∀ z ∈ W, L z x) : Compatible L (insert x W) := by
  intro u um v vm
  rcases mem_insert.mp um with a|a <;> rcases mem_insert.mp vm with e|e
  · rw [a,e]
    exact h.refl _ xm
  · rw [a]
    exact h.symm _ _ (cx v e)
  · rw [e]
    exact cx u a
  · exact ok _ a _ e

theorem Zone.more (h : Zone G U L r b d) (sub : W ⊆ U)
    (ok : Compatible L W) (su : S ⊆ U) (large : W.card*b < S.card) :
    ∃ x ∈ S, Compatible L (insert x W) := by
  have := h.budget sub su
  obtain ⟨x,m⟩ := card_pos.mp (show 0 < (available L W S).card by omega)
  obtain ⟨xs,cx⟩ := mem_available.mp m
  exact ⟨x,xs,h.add ok (su xs) cx⟩

theorem Zone.extra_edge (h : Zone G U L r b d) (p : Largest G U A d)
    (sub : W ⊆ U) (ok : Compatible L W) (size : W.card ≤ 5)
    (su : S ⊆ U) (large : A.card+16*d ≤ S.card) :
    ∃ x ∈ S, ∃ y ∈ S, G.Adj x y ∧ Compatible L (insert y (insert x W)) := by
  let R := available L W S
  have rs : R ⊆ S := filter_subset _ _
  have ru := rs.trans su
  have big : A.card < R.card := by
    have room := h.budget sub su
    have := Nat.mul_le_mul_right b size
    have := h.small
    have := h.positive
    unfold R
    omega
  obtain ⟨x,xm,many⟩ := p.vertex ru big
  have cut := h.add ok (ru xm) (mem_available.mp xm).2
  have fin := insert_subset (ru xm) sub
  have count : (insert x W).card ≤ 6 := (card_insert_le _ _).trans (by omega)
  have bound : (insert x W).card*b < (nbr G R x).card := by
    have := Nat.mul_le_mul_right b count
    have := h.small
    omega
  obtain ⟨y,ym,two⟩ := h.more fin cut ((nbr_sub _ _ _).trans ru) bound
  exact ⟨x,rs xm,y,rs (mem_nbr.mp ym).1,(mem_nbr.mp ym).2.symm,two⟩

end Erdos917.Region
