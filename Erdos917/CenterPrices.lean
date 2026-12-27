import Erdos917.CenterLimit

/-!
# Shore estimates under a common-neighbor ceiling
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V} {P z : ℝ}
    {m i q : ℕ}

theorem center_extra_cap (F : SimpleGraph V)
    (low : totalCost F 4 ≤ ((Fintype.card V : ℝ)+2)*(Fintype.card V+2)) (a : V) (A : Finset V) :
    extraCost F A (cost F 4 a) ≤ ((Fintype.card V : ℝ)+2)*(Fintype.card V+2) := by
  have sub : ∑ x ∈ A, cost F 4 x ≤ totalCost F 4 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => (cost_pos F (by norm_num) x).le
  rw [extraCost_eq]
  have pos := mul_nonneg (Nat.cast_nonneg (α := ℝ) A.card)
    (cost_pos F (k := 4) (by norm_num) a).le
  linarith only [sub,pos,low,Nat.cast_nonneg (α := ℝ) (Fintype.card V),
    sq_nonneg (Fintype.card V : ℝ)]

theorem center_side (t : AnchorTriple F a b c) (best : Cheapest F a b c)
    (crit : EdgeCritical G 5) (scr : Screened G F) (s : ShoreData G F a (shore F a b c) m i q)
    (low : totalCost F 4 ≤ ((Fintype.card V : ℝ)+2)*(Fintype.card V+2))
    (cap : CenterLimit G F P) (other : z = cost F 4 b ∨ z = cost F 4 c) :
    ChosenSide (side F a b c m i q) (Fintype.card V+2 : ℝ) (cost F 4 a+cost F 4 b+cost F 4 c)
      (common3 F a b c).card ((missesThree F a b c).card+5 : ℝ)
      (between F a b c) (between F c a b) z P := by
  let w := 2*(Fintype.card V+2 : ℝ) - (cost F 4 a+cost F 4 b+cost F 4 c) - cost F 4 a - z
  have price : w = pairPrice F a b c ∨ w = pairPrice F a c b := by
    rcases other with rfl | rfl
    · exact Or.inl rfl
    right
    unfold w pairPrice
    ring
  have h := best.shore t
  have le := scr.le
  have pair := scr.toCoupled
  have pay := loss_side s t crit pair le h rfl price
  refine ⟨good_side t crit pair le s h,center_extra_cap F low a _,cap.shore t le,?_,?_,?_,?_⟩
  · change 0 ≤ extraCost F (shore F a b c) (cost F 4 a) - m*w
    rcases price with eq | eq
    · rw [eq]
      exact s.remaining t crit pair le h
    have t' : AnchorTriple F a c b := ⟨t.ac,t.ab,t.bc.symm⟩
    rw [eq,shore_swap F a b c]
    rw [shore_swap F a b c] at s h
    exact s.remaining t' crit pair le h
  · simp only [Side.demand,side,between]
    rw [holes_reverse F (shore F c a b),shore_swap F a c b]
    exact s.joint_estimate t crit pair.narrow le
  · linarith only [pay.lower,pay.f0,pay.upper]
  intro r hr
  have bd := pay.matchingBound r hr
  unfold Side.gap at bd
  have charge := mul_le_mul_of_nonneg_left pay.lower hr
  have pos := mul_nonneg hr pay.f0
  change 0 ≤ 2*r*(_ + _ - _) + _ + _ + 4*((side F a b c m i q).D - (side F a b c m i q).m*w)
  linarith only [bd,charge,pos]

end Erdos917.Accounts
