import Erdos917.RegionSmooth

/-!
# Choosing a deletion edge whose coloring meets two simultaneous tests
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}

noncomputable def candidates (G : SimpleGraph V) (A W : Finset V) (L : V → V → Prop)
    (y : V) := available L W (nbr G A y) \ W

theorem Cut.candidates (h : Cut G U A T L r b d)
    (sub : W ⊆ U) (size : W.card ≤ 2) (m : y ∈ T) :
    d ≤ (Region.candidates G A W L y).card := by
  have budget := h.zone.budget sub ((nbr_sub G A y).trans h.row)
  have room := h.dense m
  have := h.zone.positive
  have := h.zone.small
  have := Nat.mul_le_mul_right b size
  have loss := le_card_sdiff (t := available L W (nbr G A y)) (s := W)
  unfold Region.candidates
  omega

theorem Cut.target (h : Cut G U A T L r b d) (s : Scale U.card b c d)
    (sub : W ⊆ U) (size : W.card ≤ 2) (st : S ⊆ T) (many : 3*c < S.card) :
    ∃ x ∈ A, x ∉ W ∧ ∃ y ∈ S, ∃ f, Dye G x y r f ∧ ∀ z ∈ W, Test G x y f z := by
  by_contra no
  let R (y x : V) := x ∈ Region.candidates G A W L y
  have large (y : V) (m : y ∈ S) : d ≤ tally A (R y) := by
    unfold R
    rw [tally_filter]
    apply (h.candidates sub size (st m)).trans
    apply card_le_card
    intro x xm
    have xa := (mem_nbr.mp (mem_available.mp (mem_sdiff.mp xm).1).1).1
    exact mem_filter.mpr ⟨xa,xm⟩
  have few (x : V) (m : x ∈ A) : tally S (fun y => R y x) ≤ 3*b := by
    by_cases ok : ∀ z ∈ W, L x z
    · have bound := h.zone.access x (h.row m) W sub ok
      refine le_trans ?_ (bound.trans (Nat.mul_le_mul_right b (by omega)))
      apply tally_mono (st.trans h.rest)
      intro y ys good works
      obtain ⟨xx,xw⟩ := mem_sdiff.mp good
      have adj := (mem_nbr.mp (mem_available.mp xx).1).2
      obtain ⟨f,col,test⟩ := works adj
      exact no ⟨x,m,xw,y,ys,f,col,test⟩
    · have zero : tally S (fun y => R y x) = 0 := by
        unfold R
        rw [tally_filter]
        apply card_eq_zero.mpr
        apply eq_empty_of_forall_notMem
        intro y m
        have hy := (mem_filter.mp m).2
        have cx := (mem_available.mp (mem_sdiff.mp hy).1).2
        exact ok fun z zm => h.zone.symm _ _ (cx z zm)
      omega
  have a := tally_pile large few
  have lo := Nat.mul_lt_mul_of_pos_right many s.dp
  have hi := Nat.mul_le_mul_right (3*b) (card_le_card h.row)
  linarith only [a,lo,hi,s.budget,Nat.mul_le_mul_left c s.second]

theorem Cut.zero (h : Cut G U A T L r b d) (xm : x ∈ A)
    (p : Dye G x y r f) (zm : z ∈ A)
    (xz : z ≠ x) (zy : G.Adj z y) (q : Test G x y f z) : f z = 0 :=
  ((q xz zy.ne).2 zy).resolve_right (h.avoid_row xm zm p).2

theorem Cut.independent (h : Cut G U A T L r b d)
    (s : Scale U.card b c d) : FreePart G A := by
  intro u um v vm uv
  have sub : ({u,v} : Finset V) ⊆ U :=
    insert_subset (h.row um) (singleton_subset_iff.mpr (h.row vm))
  have big := h.shared (h.row um) (h.row vm) (h.best.sparse u um) (h.best.sparse v vm)
  have room : 3*c < (meet G T u v).card := by have := s.second; have := s.dp; omega
  obtain ⟨x,xm,xw,y,ym,f,col,test⟩ := h.target s sub card_le_two (meet_sub G T u v) room
  obtain ⟨_,yu,yv⟩ := mem_meet.mp ym
  have u0 := h.zero xm col um (fun e => xw (by simp [e])) yu.symm (test _ (by simp))
  have v0 := h.zero xm col vm (fun e => xw (by simp [e])) yv.symm (test _ (by simp))
  exact col.diff uv (by rw [u0]; decide) (u0.trans v0.symm)

end Erdos917.Region
