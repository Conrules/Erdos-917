import Erdos917.PlaceSet
import Erdos917.LinkSet
import Erdos917.RefinedTriangle

/-!
# Simultaneously choosing the three covers and both exterior classes
-/

namespace Erdos917.Accounts
open SimpleGraph
open scoped Classical

structure Linked (t : Data) (x y z : Loss) (w L R : ℝ) : Prop where
  base : Refined t x y z w L R
  privateLinks : LinkSet t w
  placement : PlaceSet t x y z L R

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}

theorem linked_triangle (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5)
    (scr : Screened G F) (big : 2000000 ≤ (Fintype.card V : ℝ))
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2) :
    ∃ (t : Data) (x y z : Loss) (w L R : ℝ), Linked t x y z w L R ∧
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
  have large : 60 ≤ (Fintype.card V : ℝ) := by linarith only [big]
  refine ⟨_,_,_,_,_,_,_,⟨⟨reserved_of_shores h crit scr large low u₁ u₂ u₃,
    joint_of_shores h crit scr.toCoupled scr.le lo u₁ u₂ u₃,
    fan_of_shores h crit scr low u₁ u₂,chain_payment p crit scr.toCoupled scr.le _ _ _ _ _ _ _ _ _,
    ?_,paired_of_shores p crit scr.narrow scr.le u₁ u₂ u₃,split_of_shores h crit scr low u₁ u₂,
    match_set h crit scr.toCoupled scr.le u₁ u₂ u₃,
    incident_set h crit scr.toCoupled scr.le u₁ u₂ u₃,?_,floor_link p scr low h.first,?_,?_⟩,
    link_set h crit scr big lo u₁ u₂ u₃,place_set h crit scr low u₁ u₂⟩,rfl,rfl⟩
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