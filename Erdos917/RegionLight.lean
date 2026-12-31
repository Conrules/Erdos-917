import Erdos917.RegionDual

/-!
# Vertices incident to an edge with few common neighbors
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}

noncomputable def light (G : SimpleGraph V) (T : Finset V) (b : ℕ) (x : V) :=
  (nbr G T x).filter fun z => (meet G T x z).card ≤ 3*b

theorem mem_light : z ∈ light G T b x ↔ z ∈ nbr G T x ∧ (meet G T x z).card ≤ 3*b :=
  mem_filter

theorem light_sub (G : SimpleGraph V) (T : Finset V) (b : ℕ) (x : V) :
    light G T b x ⊆ nbr G T x := filter_subset _ _

theorem Cut.partner (h : Cut G U A T L r b d) (ym : y ∈ T) :
    ∃ x ∈ A, G.Adj x y ∧ L x y := by
  have few := (tally_mono (p := fun z => ¬ L y z) ((nbr_sub G A y).trans h.row)
    (fun _ _ a => a)).trans (h.zone.few y (h.rest ym))
  have room := h.dense ym
  have := h.zone.small
  obtain ⟨x,m,cx⟩ := select (show tally (nbr G A y) (fun z => ¬ L y z) <
      (nbr G A y).card by omega)
  exact ⟨x,(mem_nbr.mp m).1,(mem_nbr.mp m).2,h.zone.symm _ _ (not_not.mp cx)⟩

theorem Cut.light_share (h : Cut G U A T L r b d)
    (xm : x ∈ A) (ym : y ∈ T) (xy : G.Adj x y) (ok : L x y) :
    (meet G T x y).card ≤ (light G T b y).card+2*b := by
  have sub : ({x,y} : Finset V) ⊆ U := insert_subset (h.row xm)
    (singleton_subset_iff.mpr (h.rest ym))
  have le := h.zone.budget sub ((meet_sub G T x y).trans h.rest)
  have size : ({x,y} : Finset V).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  refine le.trans (Nat.add_le_add (card_le_card ?_) (Nat.mul_le_mul_right _ size))
  intro z m
  obtain ⟨zm,comp⟩ := mem_available.mp m
  obtain ⟨zt,zx,zy⟩ := mem_meet.mp zm
  have xz : L x z := comp _ (by simp)
  have yz : L y z := comp _ (by simp)
  have cyz := h.zone.two (h.rest ym) (h.rest zt) yz
  have all : Compatible L {x,y,z} := by
    apply h.zone.add cyz (h.row xm)
    intro w wm
    rcases mem_insert.mp wm with e|e
    · rw [e]
      exact h.zone.symm _ _ ok
    · rw [mem_singleton.mp e]
      exact h.zone.symm _ _ xz
  exact mem_light.mpr ⟨mem_nbr.mpr ⟨zt,zy⟩,h.no_dual xm ym zt all xy zx.symm zy.symm⟩

theorem Cut.light_floor (h : Cut G U A T L r b d) (ym : y ∈ T) :
    2*(nbr G T y).card + U.card + 12*d ≤ 2*T.card + 2*(light G T b y).card := by
  obtain ⟨x,xm,xy,ok⟩ := h.partner ym
  have := h.light_share xm ym xy ok
  have := meet_floor G T x y
  have := h.row_degree xm
  have := h.zone.small
  omega

theorem three_sets (a : A ⊆ S) (b : B ⊆ S) (c : C ⊆ S) :
    A.card+B.card+C.card ≤ S.card+(A∩B).card+(A∩C).card+(B∩C).card := by
  have le : ((A∪B) ∩ C).card ≤ (A∩C).card+(B∩C).card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro z m
    simp only [mem_inter,mem_union] at *
    tauto
  have := intersect_count (union_subset a b) c
  have := card_union_add_card_inter A B
  omega

end Erdos917.Region
