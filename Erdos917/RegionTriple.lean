import Erdos917.RegionLight

/-!
# Three simultaneous tests on the sets of light neighbors
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}

theorem light_test (G : SimpleGraph V) (T : Finset V) (b : ℕ) (x y z : V)
    (yx : (light G T b y ∩ nbr G T x).card ≤ c)
    (zx : (light G T b z ∩ nbr G T x).card ≤ c)
    (yz : (light G T b y ∩ nbr G T z).card ≤ c) :
    (nbr G T x).card + (light G T b y).card + (light G T b z).card ≤ T.card + 3*c := by
  have bound := three_sets (nbr_sub G T x) ((light_sub G T b y).trans (nbr_sub _ _ _))
    ((light_sub G T b z).trans (nbr_sub _ _ _))
  have sub : light G T b y ∩ light G T b z ⊆ light G T b y ∩ nbr G T z :=
    inter_subset_inter (Subset.refl _) (light_sub _ _ _ _)
  have := (card_le_card sub).trans yz
  rw [inter_comm] at yx zx
  omega

/-- The high minimum degree forbids simultaneous small overlaps on a triangle
whose three pairs have few common neighbors in A. -/
theorem Cut.no_three (h : Cut G U A T L r b d) (cd : c ≤ d)
    (xm : x ∈ T) (ym : y ∈ T) (zm : z ∈ T)
    (a : (meet G A x y).card ≤ 2*b)
    (e : (meet G A x z).card ≤ 2*b)
    (g : (meet G A y z).card ≤ 2*b)
    (xy : (light G T b x ∩ nbr G T y).card ≤ c)
    (yx : (light G T b y ∩ nbr G T x).card ≤ c)
    (xz : (light G T b x ∩ nbr G T z).card ≤ c)
    (zx : (light G T b z ∩ nbr G T x).card ≤ c)
    (yz : (light G T b y ∩ nbr G T z).card ≤ c)
    (zy : (light G T b z ∩ nbr G T y).card ≤ c) : False := by
  have sum : (nbr G A x).card + (nbr G A y).card + (nbr G A z).card ≤ A.card+6*b := by
    have := three_sets (nbr_sub G A x) (nbr_sub G A y) (nbr_sub G A z)
    unfold meet at a e g
    omega
  have l := light_test G T b x y z yx zx yz
  have m := light_test G T b y z x zy xy zx
  have n := light_test G T b z x y xz yz xy
  have upper : (nbr G T x).card+(nbr G T y).card+(nbr G T z).card+U.card+9*d ≤
      3*T.card := by
    linarith only [l,m,n,h.light_floor xm,h.light_floor ym,h.light_floor zm,cd]
  linarith only [h.zone.deep x (h.rest xm),h.zone.deep y (h.rest ym),
    h.zone.deep z (h.rest zm),split_nbr G x h.cover,split_nbr G y h.cover,
    split_nbr G z h.cover,sum,upper,h.total,h.half,h.zone.small,h.zone.positive]

end Erdos917.Region
