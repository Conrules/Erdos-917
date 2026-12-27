import Erdos917.MarkedCost
import Erdos917.TriangleCounts

/-!
# The unused part of the greedy count

A point pays the first, second or third greedy minimum according
to its neighborhood. Subtract that charge at each point. The
remaining amounts are nonnegative and may be summed over disjoint
sets. The exact sum keeps the gain from both finite shifts.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}

noncomputable def residualCost (F : SimpleGraph V) (a b c x : V) : ℝ :=
  cost F 4 x - cost F 4 a -
    (if x ∈ outNbr F a then cost F 4 b-cost F 4 a else 0) -
    (if x ∈ outNbr F a ∩ outNbr F b then cost F 4 c-cost F 4 b else 0)

noncomputable def greedyFree (F : SimpleGraph V) (a b c : V) : ℝ :=
  totalCost F 4 - ((cost F 4 a)^2 + (cost F 4 b)^2 +
    (Fintype.card V-cost F 4 a-cost F 4 b)*cost F 4 c +
    (cost F 4 c-cost F 4 b)*(overlap F a b+5 : ℝ))

theorem residual_first {x : V} (hx : ¬F.Adj a x) :
    residualCost F a b c x = cost F 4 x-cost F 4 a := by simp [residualCost,hx]

theorem residual_second {x : V} (hx : F.Adj a x) (hy : ¬F.Adj b x) :
    residualCost F a b c x = cost F 4 x-cost F 4 b := by
  simp [residualCost,hx,hy]

theorem residual_third {x : V} (hx : F.Adj a x) (hy : F.Adj b x) :
    residualCost F a b c x = cost F 4 x-cost F 4 c := by
  simp [residualCost,hx,hy]

theorem GreedyTriangle.residual_nonneg (h : GreedyTriangle F a b c) (x : V) :
    0 ≤ residualCost F a b c x := by
  by_cases hx : F.Adj a x
  · by_cases hy : F.Adj b x
    · rw [residual_third hx hy]
      exact sub_nonneg.mpr (h.third _ (by simp [hx,hy]))
    rw [residual_second hx hy]
    exact sub_nonneg.mpr (h.second _ ((mem_outNbr F).mpr hx))
  rw [residual_first hx]
  exact sub_nonneg.mpr (h.first x)

theorem residual_total (F : SimpleGraph V) (a b c : V) :
    (∑ x, residualCost F a b c x) + 4*(cost F 4 b-cost F 4 a) +
      3*(cost F 4 c-cost F 4 b) = greedyFree F a b c := by
  have one : ((outNbr F a).card : ℝ) = Fintype.card V - cost F 4 a + 4 := by
    have w : ((outNbr F a).card : ℝ) + lack F a = Fintype.card V := by
      exact_mod_cast out_lack F a
    unfold cost
    linarith only [w]
  have two : ((outNbr F a ∩ outNbr F b).card : ℝ) =
      Fintype.card V - cost F 4 a - cost F 4 b + overlap F a b + 8 := by
    have w : ((outNbr F a ∩ outNbr F b).card : ℝ) + lack F a + lack F b =
        Fintype.card V + (overlap F a b : ℝ) := by exact_mod_cast pair_count F a b
    unfold cost
    linarith only [w]
  simp only [residualCost,sum_sub_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,card_univ,nsmul_eq_mul,one,two,greedyFree,totalCost]
  ring

theorem GreedyTriangle.last_lower (h : GreedyTriangle F a b c)
    (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G) :
    (Fintype.card V : ℝ) ≤ 4*cost F 4 c := by
  rcases (common3 F a b c).eq_empty_or_nonempty with emp | ⟨z,hz⟩
  · have eq := h.toAnchorTriple.overlap_count
    rw [emp,card_empty,Nat.cast_zero] at eq
    have inc : missesThree F a b c ⊆ absent F a ∩ absent F b := by
      intro x hx
      obtain ⟨ha,hb,_⟩ := mem_missesThree.mp hx
      simp [ha,hb]
    have cnt : ((missesThree F a b c).card : ℝ) ≤ overlap F a b := Nat.cast_le.mpr (card_le_card inc)
    linarith only [eq,cnt,h.first b,h.bc_cost,cost_pos F (by norm_num : (0 : ℝ) ≤ 4) c,
      Nat.cast_nonneg (α := ℝ) (overlap F a c),Nat.cast_nonneg (α := ℝ) (overlap F b c)]
  obtain ⟨az,bz,cz⟩ := mem_common3.mp hz
  have cap : cost F 4 z ≤ Fintype.card V + (4 : ℝ) :=
    add_le_add_left (Nat.cast_le.mpr (card_le_univ _)) _
  linarith only [marked_cost crit pair le h.ab h.ac h.bc az bz (le cz),h.first b,h.bc_cost,cap]

end Erdos917
