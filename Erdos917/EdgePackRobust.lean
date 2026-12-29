import Erdos917.EdgePackAvoid
import Erdos917.LinkRobust

/-!
# Two links tolerate simultaneous exclusions of vertices and edges
-/

namespace Erdos917.EdgePack
open SimpleGraph Finset
open scoped Classical

open Avoiding TraceFit Rooted EdgeRows Reuse

variable {V : Type*} {G : SimpleGraph V} {X Y : Finset V}
  {A : V → V → Prop} {Z : Finset (V × V)} {m k t : ℕ}


def Robust (G : SimpleGraph V) (S : Finset V) (m h : ℕ) (R : ℝ) : Prop :=
  ∀ B : Finset V, B.card ≤ h → ∀ Z : Finset (V × V), 2*(Z.card:ℝ) ≤ R →
    ¬ Cap G (restricted S B Z) m

variable [Fintype V] {F : SimpleGraph V} {δ u : ℝ} {h : ℕ}

theorem either_side (crit : EdgeCritical G 5) (le : F ≤ G)
    (mb : MatchingBound G k) (sc : Scale (Fintype.card V) δ u m k t)
    (room : (h:ℝ) ≤ δ*Fintype.card V)
    (large : ¬ Crossing.Small G F X Y h (3*δ)) :
    Robust G X m h (δ*Fintype.card V*u) ∨ Robust G Y m h (δ*Fintype.card V*u) := by
  by_contra! fail
  unfold Robust at fail
  push Not at fail
  obtain ⟨⟨B,b,Z,sz,left⟩,⟨C,c,W,sw,right⟩⟩ := fail
  have trim (Q L : Finset V) (few : L.card ≤ h) : Trimmed Q (Q \ L) h := by
    refine ⟨sdiff_subset,le_trans (card_le_card ?_) few⟩
    intro x hx
    obtain ⟨a,e⟩ := mem_sdiff.mp hx
    exact of_not_not fun v => e (mem_sdiff.mpr ⟨a,v⟩)
  obtain ⟨U,ux,T,ty,_,avail,dense⟩ := Crossing.find_rectangle large (trim X B b) (trim Y C c)
  have charge := split_cost G U T (fun p _ => p ∈ B) (fun p _ => p ∈ C) avail
  have low := away_limit crit mb sc ux left sz T
  have other := away_limit crit mb sc ty right sw U
  have rank : ((pairs G U T (fun p _ => p ∈ B) (fun p _ => p ∈ C)).card:ℝ) ≤
      ((h:ℝ)+h)*Fintype.card V := by
    exact_mod_cast pairs_bound (of_list B U G b) (of_list C T G c)
  linarith only [charge,low,other,rank,dense,count_subgraph le U T,
    mul_le_mul_of_nonneg_right room (Nat.cast_nonneg (Fintype.card V))]

theorem two_links {v a b : V} (crit : EdgeCritical G 5) (le : F ≤ G)
    (mb : MatchingBound G k) (sc : Scale (Fintype.card V) δ u m k t)
    (room : (h:ℝ) ≤ δ*Fintype.card V)
    (r : Crossing.Resistant G F h (3*δ) v a b) :
    Two (fun S => Robust G S m h (δ*Fintype.card V*u))
      (link F v a) (link F a b) (link F b v) := by
  have ha := either_side crit le mb sc room r.2.1
  have hb := either_side crit le mb sc room r.2.2
  have hv := either_side crit le mb sc room r.1
  rw [link_symm F a v] at ha
  rw [link_symm F b a] at hb
  rw [link_symm F v b] at hv
  unfold Two
  tauto

end Erdos917.EdgePack
