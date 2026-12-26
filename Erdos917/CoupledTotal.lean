import Erdos917.CoupledTriangle
import Erdos917.ExteriorTotal
import Erdos917.CoupledAlgebra

/-!
# A cost bound with distinct omitted colors

The correction for vertices missing all three anchors enters both
the excess on their common neighborhood and the total shore size.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}

theorem GreedyTriangle.strong_corrected (h : GreedyTriangle F a b c)
    (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G) :
    (cost F 4 a)^2 + (cost F 4 b)^2 + (Fintype.card V-cost F 4 a-cost F 4 b)*cost F 4 c +
      (common3 F a b c).card * ((5/3)*Fintype.card V-(cost F 4 a+cost F 4 b)-2*cost F 4 c-(missesThree F a b c).card/3) +
      shoreExtra F a b c ≤ totalCost F 4 := by
  let s := (5/3)*Fintype.card V-(cost F 4 a+cost F 4 b)-cost F 4 c-(missesThree F a b c).card/3
  have left : shore F c a b ⊆ outNbr F a ∩ outNbr F b := fun x hx =>
    mem_inter.mpr ⟨(mem_outNbr F).mpr ((mem_shore F).mp hx).2.2.1,
      (mem_outNbr F).mpr ((mem_shore F).mp hx).2.2.2⟩
  have right : common3 F a b c ⊆ outNbr F a ∩ outNbr F b := fun x hx =>
    mem_inter.mpr ⟨(mem_outNbr F).mpr (mem_common3.mp hx).1,
      (mem_outNbr F).mpr (mem_common3.mp hx).2.1⟩
  have pay := extra_nested h.third left right
    (Finset.disjoint_left.mpr fun x hx hy =>
      ((mem_shore F).mp hx).2.1 (mem_common3.mp hy).2.2) s
  have non : 0 ≤ extraCost F (common3 F a b c) s := by
    refine sum_nonneg fun x hx => sub_nonneg.mpr ?_
    obtain ⟨ax,bx,cx⟩ := mem_common3.mp hx
    unfold s
    linarith only [h.toAnchorTriple.coupled_cost crit pair le ax bx cx]
  unfold s at pay non
  unfold shoreExtra
  linarith only [h.nested,pay,non]

theorem GreedyTriangle.exterior_corrected (h : GreedyTriangle F a b c)
    (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G)
    (pos : 0 < 1.6*Fintype.card V-(cost F 4 a + cost F 4 b)-2*cost F 4 c) :
    (1.6*Fintype.card V-(cost F 4 a + cost F 4 b)-2*cost F 4 c) *
      ((thresholds F a b c)^2 + 2 * ((common3 F a b c).card : ℝ) *
        (2*Fintype.card V-(cost F 4 a+cost F 4 b+cost F 4 c)+(missesThree F a b c).card) -
        5.5*((common3 F a b c).card : ℝ)^2 -
        ((cost F 4 a)^2+(cost F 4 b)^2+(cost F 4 c)^2)) ≤
      (4*cost F 4 c+6*(1.6*Fintype.card V-(cost F 4 a + cost F 4 b)-2*cost F 4 c)) *
        shoreExtra F a b c := by
  have ma (z) (_ : z ∈ shore F a b c) := h.first z
  have mb (z) (hz : z ∈ shore F b c a) :=
    h.second z ((mem_outNbr F).mpr ((mem_shore F).mp hz).2.2.2)
  have mc (z) (hz : z ∈ shore F c a b) :=
    h.third z (mem_inter.mpr ⟨(mem_outNbr F).mpr ((mem_shore F).mp hz).2.2.1,
      (mem_outNbr F).mpr ((mem_shore F).mp hz).2.2.2⟩)
  have p := h.toAnchorTriple.weighted_exterior crit nar le ma (h.first c) pos (by linarith)
  have q := h.toAnchorTriple.rotate.weighted_exterior crit nar le mb h.bc_cost pos (by linarith)
  have r := h.toAnchorTriple.rotate.rotate.weighted_exterior crit nar le mc le_rfl pos (by linarith)
  rw [thresholds_rotate F a b c,common3_rotate F a b c,threshold_swap F b c a,
    shore_swap F b c a] at q
  rw [thresholds_rotate F b c a,thresholds_rotate F a b c,
    common3_rotate F b c a,common3_rotate F a b c] at r
  unfold thresholds at p q r ⊢
  unfold shoreExtra
  have count := mul_le_mul_of_nonneg_left (corrected_shores F a b c)
    (mul_nonneg pos.le (Nat.cast_nonneg (α := ℝ) (common3 F a b c).card))
  linarith only [p,q,r,count]

theorem GreedyTriangle.coupled_lower (h : GreedyTriangle F a b c)
    (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (pos : 0 < (Fintype.card V : ℝ)) : 0.3682 * (Fintype.card V : ℝ)^2 ≤ totalCost F 4 :=
  coupled_bound pos (cost_pos F (by norm_num) a).le (h.first b) h.bc_cost h.room
    (Nat.cast_nonneg (missesThree F a b c).card) h.shore_nonnegative
    h.base (h.strong crit pair.narrow le) (h.strong_corrected crit pair le)
    (corrected_thresholds F a b c) (h.exterior_corrected crit pair.narrow le)

end Erdos917
