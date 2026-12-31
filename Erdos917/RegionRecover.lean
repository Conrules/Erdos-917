import Erdos917.RegionTarget

/-!
# Returning to every original edge after the vertex deletion
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}

theorem Cut.two (h : Cut G U A T L r b d) (s : Scale U.card b c d) (xm : x ∈ A)
    (p : Dye G x y r f) (zm : z ∈ steady G T b c) (ym : y ∈ steady G T b c)
    (zy : G.Adj z y) (e : Smooth G T L b c z y) (q : Test G x y f z) : f z = 2 := by
  have zx : z ≠ x := fun a => h.separate (mem_steady.mp zm).1 (a.symm ▸ xm)
  rcases (q zx zy.ne).2 zy with z0|z2
  · exfalso
    have loss := tint_loss p.right (U := A) (B := meet G A z y) inter_subset_right
    have high := h.smooth_common s zm ym e zy
    rw [tally_filter,filter_true_of_mem] at loss
    · exact high.not_ge loss
    · intro u um
      obtain ⟨ua,uz,_⟩ := mem_meet.mp um
      have u0 := p.diff uz.symm (by rw [z0]; decide)
      have u2 := (h.avoid_row xm ua p).2
      simp only [mem_insert,mem_singleton]
      omega
  · exact z2

noncomputable def usable (G : SimpleGraph V) (T : Finset V) (L : V → V → Prop)
    (b c : ℕ) (u v : V) :=
  (meet G T u v).filter fun y => y ∈ steady G T b c ∧
    Smooth G T L b c u y ∧ Smooth G T L b c v y

theorem Cut.usable_loss (h : Cut G U A T L r b d) (s : Scale U.card b c d)
    (um : u ∈ steady G T b c) (vm : v ∈ steady G T b c) :
    (meet G T u v).card ≤ (usable G T L b c u v).card + 11*c := by
  let good (y : V) := y ∈ steady G T b c ∧ Smooth G T L b c u y ∧ Smooth G T L b c v y
  have cost : tally T (fun y => y ∉ steady G T b c) ≤ c := by
    have trim := s.trim G (card_le_card h.rest)
    have eq : tally T (fun y => y ∈ steady G T b c) = (steady G T b c).card := by
      rw [tally_filter]
      congr 1
      ext z
      rw [mem_filter,and_iff_right_of_imp]
      exact fun m => steady_sub _ _ _ _ m
    have := tally_split T (fun y => y ∈ steady G T b c)
    omega
  have bad : tally (meet G T u v) (fun y => ¬good y) ≤ 11*c := by
    have lo := (tally_or T (fun y => ¬Smooth G T L b c u y)
      (fun y => ¬Smooth G T L b c v y)).trans
        (Nat.add_le_add (h.regular s um) (h.regular s vm))
    apply le_trans _ (show c+(5*c+5*c) ≤ 11*c by omega)
    apply le_trans _ ((tally_or T _ _).trans (Nat.add_le_add cost lo))
    apply tally_mono (meet_sub _ _ _ _)
    intro y _ no
    unfold good at no
    tauto
  have cnt := tally_split (meet G T u v) good
  have eq : tally (meet G T u v) good = (usable G T L b c u v).card := by
    unfold tally usable
    congr 1
    ext y
    simp [good]
  omega

theorem Cut.all_edges (h : Cut G U A T L r b d) (s : Scale U.card b c d)
    (um : u ∈ steady G T b c) (vm : v ∈ steady G T b c)
    (uv : G.Adj u v) : (meet G T u v).card ≤ 14*c := by
  by_contra! high
  have l := h.usable_loss s um vm
  have big : 3*c < (usable G T L b c u v).card := by omega
  have sub : ({u,v} : Finset V) ⊆ U := insert_subset (h.rest (mem_steady.mp um).1)
    (singleton_subset_iff.mpr (h.rest (mem_steady.mp vm).1))
  obtain ⟨x,xm,_,y,ym,f,col,test⟩ := h.target s sub card_le_two
    ((filter_subset _ _).trans (meet_sub _ _ _ _)) big
  obtain ⟨yt,ys,uy,vy⟩ := mem_filter.mp ym
  obtain ⟨_,yu,yv⟩ := mem_meet.mp yt
  have u2 := h.two s xm col um ys yu.symm uy (test _ (by simp))
  have v2 := h.two s xm col vm ys yv.symm vy (test _ (by simp))
  exact col.diff uv (by rw [u2]; decide) (u2.trans v2.symm)

theorem Cut.all_common (h : Cut G U A T L r b d) (s : Scale U.card b c d)
    (um : u ∈ steady G T b c) (vm : v ∈ steady G T b c)
    (uv : G.Adj u v) : 6*d ≤ (meet G A u v).card := by
  have := h.zone.deep.common (h.rest (mem_steady.mp um).1) (h.rest (mem_steady.mp vm).1)
  have := h.all_edges s um vm uv
  have := split_meet G u v h.cover
  have := s.second
  omega

end Erdos917.Region
