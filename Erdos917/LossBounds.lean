import Erdos917.LossSide

/-!
# Simultaneous estimates for the same minimum cover

Either of the two other anchors may serve as the center for the
matched-edge charge. Choosing the cheaper center strengthens
the inequality without changing any of the loss coordinates.
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}
    {m i q : ℕ} {S w : ℝ}

theorem loss_matching (s : ShoreData G F a (shore F a b c) m i q)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (minimum : ∀ z ∈ shore F a b c, cost F 4 a ≤ cost F 4 z)
    (price : w = pairPrice F a b c ∨ w = pairPrice F a c b) (r : ℝ) (hr : 0 ≤ r) :
    let p := side F a b c m i q
    let l := losses G F a b c m q
    2*r*l.J ≤ 2*r*p.m*(2*p.m+p.gap) + r^2*p.m^2 + p.gap^2 + 4*(p.D-p.m*w) := by
  simp only [losses,Side.gap,side]
  rcases price with rfl | rfl
  · linarith only [s.arc_reserve t crit pair le minimum hr]
  have t' : AnchorTriple F a c b := ⟨t.ac,t.ab,t.bc.symm⟩
  rw [shore_swap F a b c] at s minimum ⊢
  linarith only [s.arc_reserve t' crit pair le minimum hr]

theorem loss_side (s : ShoreData G F a (shore F a b c) m i q)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (minimum : ∀ z ∈ shore F a b c, cost F 4 a ≤ cost F 4 z)
    (total : S = cost F 4 a+cost F 4 b+cost F 4 c)
    (price : w = pairPrice F a b c ∨ w = pairPrice F a c b) :
    WithLoss (side F a b c m i q) (losses G F a b c m q) (Fintype.card V+2 : ℝ)
      S (common3 F a b c).card (between F a b c) (between F c a b) w := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := loss_bounds s t crit pair.narrow le
  refine ⟨h₀,h₁,h₂,h₃,h₄,?_,loss_lower s le,?_,
    loss_matching s t crit pair le minimum price,loss_rectangle s t crit pair.narrow le,?_⟩
  · simpa only [side,losses,add_comm] using s.arc_price t crit pair.narrow le minimum
  · intro r hr
    simp only [Side.gap,side,losses,shoreArcs]
    split_ifs with big
    · obtain ⟨I,hI,size⟩ := s.exactCover big
      linarith only [hI.observer_cover t crit pair.narrow le minimum size r]
    have pos : 0 ≤ extraCost F (shore F a b c) (cost F 4 a) :=
      sum_nonneg fun x hx => sub_nonneg.mpr (minimum x hx)
    have margin : 0 ≤ cost F 4 a - (shore F a b c).card := by
      linarith only [shore_margin F a b c]
    rw [mul_zero]
    positivity
  · intro pos
    simp only [Side.margin,side,losses,total,shoreArcs] at pos ⊢
    split_ifs with big
    · exact t.shifted_payment crit pair le minimum pos le_rfl
    have non : 0 ≤ extraCost F (shore F a b c) (cost F 4 a) :=
      sum_nonneg fun x hx => sub_nonneg.mpr (minimum x hx)
    have cp := cost_pos F (by norm_num : (0 : ℝ) ≤ 4) a
    rw [mul_zero]
    positivity

theorem WithLoss.pay {s : Side} {l : Loss} {n S u p q w : ℝ}
    (h : WithLoss s l n S u p q w) (hc : 0 < s.c) (hd : 0 ≤ s.D)
    (a b : ℝ) (ha : 0 < a) (small : 3*a < 2*b)
    (test : 0 ≤ 2*b*s.margin n S-a*(6*s.c+3*s.margin n S)) :
    0 ≤ b*s.D - a*(s.D+l.J) :=
  payment hc hd (le_refl _) h.rate ha small test

end Erdos917.Accounts
