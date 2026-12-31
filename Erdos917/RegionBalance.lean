import Erdos917.RegionCircuitTest

/-!
# Counting incidence along an odd circuit on both sides of the partition
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}
  {l : ℕ} {p : ℕ → V}

theorem Cut.cycle_room (h : Cut G U A T L r b d) (s : Scale U.card b c d)
    (a : Circuit G (steady G T b c) l p) :
    (points l p).card*b ≤ d :=
  (Nat.mul_le_mul (points_le l p) s.first).trans (h.circuit_cost s a)

theorem Cut.not_three (h : Cut G U A T L r b d) (s : Scale U.card b c d)
    (a : Circuit G (steady G T b c) 3 p) : False := by
  have sub := (a.sub.trans (steady_sub _ _ _ _)).trans h.rest
  have cost := h.cycle_room s a
  have high : 6*d ≤ (meet G A (p 0) (p 1)).card :=
    h.all_common s (a.member 0) (a.member 1) (a.edge 0 (by decide))
  have room := h.zone.budget sub ((meet_sub G A (p 0) (p 1)).trans h.row)
  have := s.dp
  obtain ⟨x,m⟩ := card_pos.mp (show 0 < (available L (points 3 p)
    (meet G A (p 0) (p 1))).card by omega)
  obtain ⟨mx,all⟩ := mem_available.mp m
  obtain ⟨xa,x0,x1⟩ := mem_meet.mp mx
  apply h.not_almost s a xa (fun u um => h.zone.symm _ _ (all u um))
    (a.on (i := 2) (by decide))
  intro u um ne
  obtain ⟨i,hi,rfl⟩ := mem_image.mp um
  have := mem_range.mp hi
  have n : i ≠ 2 := fun e => ne (congrArg p e)
  rcases show i = 0 ∨ i = 1 by omega with e|e
  · exact e.symm ▸ x0
  · exact e.symm ▸ x1

theorem Cut.total_missed (h : Cut G U A T L r b d) (s : Scale U.card b c d)
    (a : Circuit G (steady G T b c) l p) :
    (∑ i ∈ range l, (nbr G A (p i)).card) + 2*A.card ≤ l*A.card + 2*d := by
  let B := available L (points l p) A
  have room : A.card ≤ B.card + d :=
    (h.zone.budget ((a.sub.trans (steady_sub _ _ _ _)).trans h.rest) h.row).trans
      (Nat.add_le_add_left (h.cycle_room s a) _)
  have bs : B ⊆ A := filter_subset _ _
  have gain (x : V) (m : x ∈ A) :
      traces G l p x + (if x ∈ B then 2 else 0) ≤ l := by
    split
    · next yes =>
      exact h.misses s a m (fun u um => h.zone.symm _ _ ((mem_available.mp yes).2 u um))
    · rw [add_zero]
      exact (tally_le _ _).trans (card_range _).le
  have eq : ∑ x ∈ A, (if x ∈ B then 2 else 0) = B.card*2 := by
    rw [← sum_filter]
    have e : (A.filter fun x => x ∈ B) = B := by
      ext x
      rw [mem_filter,and_iff_right_of_imp]
      exact fun m => bs m
    rw [e,sum_const,smul_eq_mul]
  have sum := sum_le_sum gain
  rw [sum_add_distrib,sum_visits,eq,sum_const,smul_eq_mul] at sum
  linarith only [sum,room]

theorem Cut.total_lower (h : Cut G U A T L r b d) (s : Scale U.card b c d)
    (a : Circuit G (steady G T b c) l p) :
    l*(U.card+20*d) ≤ 2*((∑ i ∈ range l, (nbr G A (p i)).card)+
      (∑ i ∈ range l, (nbr G (steady G T b c) (p i)).card) + l*c) := by
  have piece (i : ℕ) (_ : i ∈ range l) :
      U.card+20*d ≤ 2*((nbr G A (p i)).card +
        (nbr G (steady G T b c) (p i)).card + c) := by
    have := h.zone.deep (p i) (h.rest (mem_steady.mp (a.member i)).1)
    have := split_nbr G (p i) h.cover
    have := trim_nbr G (p i) (steady_sub G T b c)
    have := s.trim G (card_le_card h.rest)
    omega
  have total := sum_le_sum piece
  rw [sum_const,← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,card_range,
    smul_eq_mul,smul_eq_mul] at total
  exact total

theorem Cut.binary (h : Cut G U A T L r b d) (s : Scale U.card b c d) :
    Binary G (steady G T b c) := by
  by_contra no
  obtain ⟨l,p,a⟩ := odd_circuit no
  have long : 5 ≤ l := by
    have ne : l ≠ 3 := by
      rintro rfl
      exact h.not_three s a
    have := a.short
    have := a.parity
    omega
  have bound : 2*A.card ≤ U.card := by have := h.small; omega
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le long
  have comp : 2*A.card*l + 4*U.card ≤ U.card*l + 8*A.card := by
    rw [eq]
    linarith only [bound,Nat.mul_le_mul_right k bound]
  linarith only [comp,h.total,h.total_lower s a,h.total_missed s a,a.sum_le long,
    card_le_card (steady_sub G T b c),Nat.mul_le_mul_right d long,h.circuit_cost s a,s.dp]

end Erdos917.Region
