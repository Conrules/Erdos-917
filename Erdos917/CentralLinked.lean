import Erdos917.CentralBudget

/-!
# Greedy data with a relaxed common-neighbor ceiling
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

variable {τ : ℕ}

structure CentralSplit (τ : ℕ) (t : Data) (x y z : Loss) (w L R : ℝ) : Prop where
  old : CentralBudget t x y z w
  joint : JointBound t z
  chain : ChainPayment t w
  dual : PairedRows t x y z
  split : RateSplitPrice τ t x y w L R
  pairs : MatchSet t x y z
  localPrice : IncidentSet t x y z
  gap : (τ : ℝ)/1000 * t.n ≤ t.b.c+t.d.c
  first : t.u+t.a.y+t.a.c ≤ 0.802*t.n
  second : t.u+t.b.y+t.a.c ≤ 0.802*t.n
  third : t.u+t.d.y+t.a.c ≤ 0.802*t.n

structure CentralLinked (τ : ℕ) (t : Data) (x y z : Loss) (w L R : ℝ) : Prop where
  base : CentralSplit τ t x y z w L R
  privateLinks : LinkSet t w
  placement : RatePlaceSet τ t x y z L R

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}

theorem central_linked_of_shores (h : GreedyTriangle F a b c) (crit : EdgeCritical G 5)
    (scr : Screened G F) (big : 2000000 ≤ (Fintype.card V : ℝ))
    (low : totalCost F 4 < 0.3958*(Fintype.card V : ℝ)^2) (rate : TriangleRate F τ)
    {m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃ : ℕ}
    (u₁ : ShoreData G F a (shore F a b c) m₁ b₁ q₁)
    (u₂ : ShoreData G F b (shore F b c a) m₂ b₂ q₂)
    (u₃ : ShoreData G F c (shore F c a b) m₃ b₃ q₃) :
    CentralLinked τ (graphData F a b c m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃)
      (losses G F a b c m₁ q₁) (losses G F b c a m₂ q₂) (losses G F c a b m₃ q₃)
      (extraCost F (common3 F a b c) (cost F 4 c))
      (singlesBill F a b c (singleView F b c a)) (singlesBill F a b c (singleView F a b c)) := by
  have p := h.toAnchorTriple
  have q := p.rotate
  have r := q.rotate
  have lo : totalCost F 4 < 0.398*(Fintype.card V : ℝ)^2 := by
    linarith only [low,sq_nonneg (Fintype.card V : ℝ)]
  refine ⟨⟨central_budget h crit scr lo u₁ u₂ u₃,
    joint_of_shores h crit scr.toCoupled scr.le lo u₁ u₂ u₃,
    chain_payment p crit scr.toCoupled scr.le _ _ _ _ _ _ _ _ _,
    paired_of_shores p crit scr.narrow scr.le u₁ u₂ u₃,rate_split_of_shores h crit scr rate u₁ u₂,
    match_set h crit scr.toCoupled scr.le u₁ u₂ u₃,
    incident_set h crit scr.toCoupled scr.le u₁ u₂ u₃,?_,relaxed_common p scr low h.first,?_,?_⟩,
    link_set h crit scr big lo u₁ u₂ u₃,rate_place_set h crit scr rate u₁ u₂⟩
  · simp only [graphData,side]
    linarith only [rate p h.first]
  · have bound := relaxed_common q scr low h.first
    rw [common3_rotate F a b c] at bound
    exact bound
  have bound := relaxed_common r scr low h.first
  rw [common3_rotate F b c a,common3_rotate F a b c] at bound
  exact bound

end Erdos917.Accounts
