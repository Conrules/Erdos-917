import Erdos917.RegionRows

/-!
# Two sets obtained by maximizing with a positive internal degree cap
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}

structure Cut (G : SimpleGraph V) (U A T : Finset V) (L : V → V → Prop)
    (r b d : ℕ) : Prop where
  zone : Zone G U L r b d
  live : U.Nonempty
  best : Largest G U A d
  other : T = U \ A

theorem Cut.row (h : Cut G U A T L r b d) : A ⊆ U := h.best.sub

theorem Cut.rest (h : Cut G U A T L r b d) : T ⊆ U := h.other.symm ▸ sdiff_subset

theorem Cut.cover (h : Cut G U A T L r b d) : U ⊆ A ∪ T := by
  rw [h.other]
  intro x m
  by_cases xa : x ∈ A
  · exact mem_union_left _ xa
  · exact mem_union_right _ (mem_sdiff.mpr ⟨m,xa⟩)

theorem Cut.separate (h : Cut G U A T L r b d) (m : z ∈ T) : z ∉ A :=
  (mem_sdiff.mp (h.other ▸ m : z ∈ U \ A)).2

theorem Cut.total (h : Cut G U A T L r b d) : A.card + T.card = U.card := by
  rw [h.other,add_comm]
  exact card_sdiff_add_card_eq_card h.row

theorem Cut.half (h : Cut G U A T L r b d) : U.card + 18*d ≤ 4*A.card :=
  h.best.half h.zone h.live

theorem Cut.small (h : Cut G U A T L r b d) : 2*A.card + 16*d ≤ U.card := by
  obtain ⟨x,m⟩ := h.best.single h.live
  have := h.best.sparse x m
  have := h.zone.deep x (h.row m)
  have := split_nbr G x h.cover
  have := nbr_le G T x
  have := h.total
  omega

theorem Cut.across (h : Cut G U A T L r b d) (xm : x ∈ U)
    (rare : (nbr G A x).card ≤ 2*d) :
    U.card+16*d ≤ 2*(nbr G T x).card := by
  have := h.zone.deep x xm
  have := split_nbr G x h.cover
  omega

theorem Cut.row_degree (h : Cut G U A T L r b d) (xm : x ∈ A) :
    U.card + 16*d ≤ 2*(nbr G T x).card :=
  h.across (h.row xm) (h.best.sparse _ xm)

theorem Cut.rest_degree (h : Cut G U A T L r b d) (ym : y ∈ T) :
    18*d ≤ (nbr G T y).card := by
  have := h.small
  have := h.zone.deep y (h.rest ym)
  have := split_nbr G y h.cover
  have := nbr_le G A y
  omega

theorem Cut.shared (h : Cut G U A T L r b d) (xm : x ∈ U) (um : u ∈ U)
    (xr : (nbr G A x).card ≤ 2*d) (ur : (nbr G A u).card ≤ 2*d) :
    A.card + 16*d ≤ (meet G T x u).card := by
  have := h.across xm xr
  have := h.across um ur
  have := h.total
  have := meet_floor G T x u
  omega

theorem Cut.mixed (h : Cut G U A T L r b d) (xm : x ∈ A) (um : u ∈ U) :
    18*d ≤ (meet G T x u).card := by
  have := h.zone.deep.common (h.row xm) um
  have := split_meet G x u h.cover
  have le : (meet G A x u).card ≤ (nbr G A x).card := card_le_card inter_subset_left
  have := h.best.sparse x xm
  omega

end Erdos917.Region
