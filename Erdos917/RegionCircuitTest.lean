import Erdos917.RegionRecover
import Erdos917.RegionVisits

/-!
# Testing all positions at once, including a possible missed vertex
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}
  {l : ℕ} {p : ℕ → V}

theorem Cut.loop_target (h : Cut G U A T L r b d) (s : Scale U.card b c d)
    (xm : x ∈ A) (sub : W ⊆ steady G T b c) (ok : ∀ u ∈ W, L x u)
    (size : W.card*c ≤ d) (zw : z ∈ W) :
    ∃ y ∈ steady G T b c, y ∉ W ∧ G.Adj z y ∧ Smooth G T L b c z y ∧
      ∃ f, Dye G x y r f ∧ ∀ u ∈ W, Test G x y f u := by
  let S := meet G (steady G T b c) x z
  have zm := sub zw
  have st := steady_sub G T b c
  have big : 17*d ≤ S.card := by
    have m := h.mixed xm (h.rest (st zm))
    have t := s.trim G (card_le_card h.rest)
    have eq : meet G T x z ∩ steady G T b c = S := by
      ext u
      simp only [mem_inter,mem_meet,S]
      exact ⟨fun a => ⟨a.2,a.1.2⟩,fun a => ⟨⟨st a.1,a.2⟩,a.1⟩⟩
    have le := intersect_count (meet_sub G T x z) st
    rw [eq] at le
    have := s.second
    omega
  have sT := (meet_sub G (steady G T b c) x z).trans st
  have a : tally S (fun y => ¬Works G x y r W) ≤ (W.card+1)*b :=
    (tally_mono (sT.trans h.rest) (fun _ _ he => he)).trans
      (h.zone.access x (h.row xm) W ((sub.trans st).trans h.rest) ok)
  have e : tally S (fun y => ¬Smooth G T L b c z y) ≤ 5*c :=
    (tally_mono sT (fun _ _ he => he)).trans (h.regular s zm)
  have f : tally S (fun y => y ∈ W) ≤ W.card := by
    rw [tally_filter]
    exact card_le_card fun _ m => (mem_filter.mp m).2
  have eb := (tally_or S _ _).trans (Nat.add_le_add e f)
  have bound := (tally_or S _ _).trans (Nat.add_le_add a eb)
  have room : (W.card+1)*b+(5*c+W.card) < S.card := by
    have wc := (Nat.mul_le_mul_left W.card s.first).trans size
    have w : W.card ≤ d := (Nat.le_mul_of_pos_right W.card s.cp).trans size
    have := s.dp
    have := s.first
    have := s.second
    rw [Nat.add_mul]
    omega
  obtain ⟨y,ym,yes⟩ := select (bound.trans_lt room)
  obtain ⟨ys,yx,yz⟩ := mem_meet.mp ym
  have works : Works G x y r W := Classical.byContradiction fun a => yes (.inl a)
  exact ⟨y,ys,fun e => yes (.inr (.inr e)),yz.symm,
    Classical.byContradiction fun a => yes (.inr (.inl a)),works yx.symm⟩

theorem Cut.not_almost (h : Cut G U A T L r b d) (s : Scale U.card b c d)
    (a : Circuit G (steady G T b c) l p)
    (xm : x ∈ A) (ok : ∀ u ∈ points l p, L x u)
    (zw : z ∈ points l p)
    (sees : ∀ u ∈ points l p, u ≠ z → G.Adj x u) : False := by
  have size := (Nat.mul_le_mul_right c (points_le l p)).trans (h.circuit_cost s a)
  obtain ⟨y,ym,yw,zy,sm,f,col,test⟩ := h.loop_target s xm a.sub ok size zw
  have z2 := h.two s xm col (a.sub zw) ym zy sm (test z zw)
  have names (u : V) (m : u ∈ points l p) : f u = 1 ∨ f u = 2 := by
    by_cases eq : u = z
    · exact .inr (eq.symm ▸ z2)
    have ux := (sees u m eq).symm
    have uy : u ≠ y := fun e => yw (e ▸ m)
    exact ((test u m) ux.ne uy).1 ux
  refine a.no_pair names ?_
  intro i hi
  have := names _ (a.on hi.le)
  exact col.diff (a.edge i hi) (by omega)

theorem Cut.misses (h : Cut G U A T L r b d) (s : Scale U.card b c d)
    (a : Circuit G (steady G T b c) l p)
    (xm : x ∈ A) (ok : ∀ u ∈ points l p, L x u) :
    traces G l p x + 2 ≤ l := by
  by_contra! bad
  obtain ⟨z,zw,sees⟩ := a.one_missed (x := x) (by omega)
  exact h.not_almost s a xm ok zw sees

end Erdos917.Region
