import Erdos917.IncidentSide
import Erdos917.TwoTransfer

/-!
# One realization of the strengthened inequalities

All matching, incidence and exterior prices refer to the same
three covers and the same choice of greedy anchors.
-/

namespace Erdos917.Accounts
open SimpleGraph
open scoped Classical

structure Refined (t : Data) (x y z : Loss) (w L R : ℝ) : Prop where
  old : Reserved t x y z w
  joint : JointBound t z
  fan : Fan t x y w
  chain : ChainPayment t w
  left : w ≤ t.left
  dual : PairedRows t x y z
  split : SplitPrice t x y w L R
  pairs : MatchSet t x y z
  localPrice : IncidentSet t x y z
  gap : 0.758*t.n ≤ t.b.c+t.d.c
  first : t.u+t.a.y+t.a.c ≤ 0.8*t.n
  second : t.u+t.b.y+t.a.c ≤ 0.8*t.n
  third : t.u+t.d.y+t.a.c ≤ 0.8*t.n

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}

theorem refined_triangle (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5)
    (scr : Screened G F) (big : 60 ≤ (Fintype.card V : ℝ))
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2) :
    ∃ (t : Data) (x y z : Loss) (w L R : ℝ), Refined t x y z w L R ∧
      t.n = (Fintype.card V : ℝ)+2 ∧
      t.C = totalCost F 4 + 2*cost F 4 c := by
  have p := h.toAnchorTriple
  have q := p.rotate
  have r := q.rotate
  obtain ⟨m₁,b₁,q₁,u₁⟩ := p.data crit scr.narrow scr.le
  obtain ⟨m₂,b₂,q₂,u₂⟩ := q.data crit scr.narrow scr.le
  obtain ⟨m₃,b₃,q₃,u₃⟩ := r.data crit scr.narrow scr.le
  have lo : totalCost F 4 < 0.398*(Fintype.card V : ℝ)^2 := by
    linarith only [low,sq_nonneg (Fintype.card V : ℝ)]
  refine ⟨_,_,_,_,_,_,_,⟨reserved_of_shores h crit scr big low u₁ u₂ u₃,
    joint_of_shores h crit scr.toCoupled scr.le lo u₁ u₂ u₃,
    fan_of_shores h crit scr low u₁ u₂,chain_payment p crit scr.toCoupled scr.le _ _ _ _ _ _ _ _ _,
    ?_,paired_of_shores p crit scr.narrow scr.le u₁ u₂ u₃,split_of_shores h crit scr low u₁ u₂,
    match_set h crit scr.toCoupled scr.le u₁ u₂ u₃,
    incident_set h crit scr.toCoupled scr.le u₁ u₂ u₃,?_,floor_link p scr low h.first,?_,?_⟩,rfl,rfl⟩
  · rw [data_left]
    exact le_add_of_nonneg_left h.exterior_nonneg
  · simp only [graphData,side]
    linarith only [p.cost_gap_758 crit scr low h.first]
  · have bound := floor_link q scr low h.first
    rw [common3_rotate F a b c] at bound
    exact bound
  have bound := floor_link r scr low h.first
  rw [common3_rotate F b c a,common3_rotate F a b c] at bound
  exact bound

end Erdos917.Accounts