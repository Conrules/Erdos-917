import Erdos917.RegionSteady
import Erdos917.RegionTriple

/-!
# Common neighbors of every remaining regular pair
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}

theorem Cut.smooth_triangle (h : Cut G U A T L r b d) (cd : c ≤ d)
    (xm : x ∈ T) (ym : y ∈ T) (zm : z ∈ T)
    (exy : G.Adj x y) (exz : G.Adj x z) (eyz : G.Adj y z)
    (xy : Smooth G T L b c x y) (xz : Smooth G T L b c x z) (yz : Smooth G T L b c y z)
    (ta : 3*b < (meet G T x y).card)
    (tb : 3*b < (meet G T x z).card)
    (tc : 3*b < (meet G T y z).card) : False :=
  h.no_three cd xm ym zm (h.either xm ym xy.1 exy ta) (h.either xm zm xz.1 exz tb)
    (h.either ym zm yz.1 eyz tc)
    (xy.bound exy) ((xy.flip h.zone).bound exy.symm)
    (xz.bound exz) ((xz.flip h.zone).bound exz.symm)
    (yz.bound eyz) ((yz.flip h.zone).bound eyz.symm)

theorem Cut.triangle_choice (h : Cut G U A T L r b d) (s : Scale U.card b c d)
    (xm : x ∈ steady G T b c) (ym : y ∈ steady G T b c)
    (xy : Smooth G T L b c x y) (e : G.Adj x y) :
    (meet G T x y).card ≤ 12*c := by
  by_contra! high
  let S := meet G T x y
  let P (u z : V) := ¬Smooth G T L b c u z ∨ z ∈ light G T b u
  have bad (u v : V) (um : u ∈ steady G T b c)
      (pair : Smooth G T L b c u v) (uv : G.Adj u v) (sub : S ⊆ nbr G T v) :
      tally S (P u) ≤ 6*c := by
    have fail := (tally_mono (p := fun z => ¬Smooth G T L b c u z)
      (meet_sub G T x y) (fun _ _ a => a)).trans (h.regular s um)
    have small : tally S (fun z => z ∈ light G T b u) ≤ c := by
      rw [tally_filter]
      apply le_trans _ (pair.bound uv)
      apply card_le_card
      intro z m
      obtain ⟨zs,l⟩ := mem_filter.mp m
      exact mem_inter.mpr ⟨l,sub zs⟩
    apply (tally_or _ _ _).trans
    exact (Nat.add_le_add fail small).trans (by omega)
  have a := bad x y xm xy e inter_subset_right
  have g := bad y x ym (xy.flip h.zone) e.symm inter_subset_left
  have le := (tally_or S (P x) (P y)).trans (Nat.add_le_add a g)
  have large : 6*c+6*c < S.card := by unfold S; omega
  obtain ⟨z,zm,skip⟩ := select (le.trans_lt large)
  obtain ⟨zt,zx,zy⟩ := mem_meet.mp zm
  have split (u : V) (n : z ∈ nbr G T u) (ok : ¬P u z) :
      Smooth G T L b c u z ∧ 3*b < (meet G T u z).card := by
    exact ⟨Classical.byContradiction fun f => ok (.inl f),
      lt_of_not_ge fun f => ok (.inr (mem_light.mpr ⟨n,f⟩))⟩
  obtain ⟨xz,tb⟩ := split x (mem_inter.mp zm).1 (fun a => skip (.inl a))
  obtain ⟨yz,tc⟩ := split y (mem_inter.mp zm).2 (fun a => skip (.inr a))
  exact h.smooth_triangle s.second (mem_steady.mp xm).1 (mem_steady.mp ym).1 zt
    e zx.symm zy.symm xy xz yz (by have := s.first; omega) tb tc

theorem Cut.smooth_common (h : Cut G U A T L r b d) (s : Scale U.card b c d)
    (xm : x ∈ steady G T b c) (ym : y ∈ steady G T b c)
    (xy : Smooth G T L b c x y) (e : G.Adj x y) :
    r < (meet G A x y).card := by
  have := h.triangle_choice s xm ym xy e
  have := h.zone.deep.common (h.rest (mem_steady.mp xm).1) (h.rest (mem_steady.mp ym).1)
  have := split_meet G x y h.cover
  have := h.zone.rare
  have := h.zone.small
  have := h.zone.positive
  have := s.second
  omega

end Erdos917.Region
