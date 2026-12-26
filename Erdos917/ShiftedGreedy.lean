import Erdos917.ShiftedShore

/-!
# The greedy cost with the pair overlap retained

The two nested neighborhood sizes contribute an additional term
proportional to the gap between the last two greedy costs.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}

theorem GreedyTriangle.nested_overlap (h : GreedyTriangle F a b c) :
    (cost F 4 a)^2 + (cost F 4 b)^2 + (Fintype.card V-cost F 4 a-cost F 4 b)*cost F 4 c +
      (cost F 4 c-cost F 4 b) * (overlap F a b + 5 : ℝ) +
      extraCost F (outNbr F a ∩ outNbr F b) (cost F 4 c) +
      (extraCost F (shore F a b c) (cost F 4 a) + extraCost F (shore F b a c) (cost F 4 b)) ≤
    totalCost F 4 := by
  have first := extra_nested (S := univ) (F := F) (fun x _ => h.first x)
    (subset_univ (shore F a b c)) (subset_univ (outNbr F a))
    (Finset.disjoint_left.mpr fun x hx hy => ((mem_shore F).mp hx).2.1 ((mem_outNbr F).mp hy))
    (cost F 4 b)
  have next : shore F b a c ⊆ outNbr F a :=
    fun _ hx => (mem_outNbr F).mpr ((mem_shore F).mp hx).2.2.1
  have second := extra_nested h.second next
    (show outNbr F a ∩ outNbr F b ⊆ outNbr F a from inter_subset_left)
    (Finset.disjoint_left.mpr fun x hx hy =>
      ((mem_shore F).mp hx).2.1 ((mem_outNbr F).mp (mem_inter.mp hy).2)) (cost F 4 c)
  rw [extraCost_eq F univ,card_univ] at first
  have eq : ((outNbr F a ∩ outNbr F b).card : ℝ) + lack F a + lack F b =
      Fintype.card V + (overlap F a b : ℝ) := by exact_mod_cast pair_count F a b
  have count : (Fintype.card V : ℝ) - cost F 4 a - cost F 4 b +
      (overlap F a b + 5 : ℝ) ≤ (outNbr F a ∩ outNbr F b).card := by
    unfold cost
    linarith only [eq]
  unfold totalCost
  linarith only [first,second,
    mul_le_mul_of_nonneg_right (degree_four F a) (sub_nonneg.mpr (h.first b)),
    mul_le_mul_of_nonneg_right count (sub_nonneg.mpr h.bc_cost)]

theorem GreedyTriangle.nested_with (h : GreedyTriangle F a b c) {s : ℝ}
    (hs : ∀ x ∈ common3 F a b c, s ≤ cost F 4 x) :
    (cost F 4 a)^2 + (cost F 4 b)^2 + (Fintype.card V+2-cost F 4 a-cost F 4 b)*cost F 4 c +
      (cost F 4 c-cost F 4 b) * (overlap F a b + 5 : ℝ) +
      (common3 F a b c).card * (s-cost F 4 c) +
      shoreExtra F a b c ≤ totalCost F 4 + 2*cost F 4 c := by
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
    exact hs x hx
  unfold shoreExtra
  linarith only [h.nested_overlap,pay,non]

theorem GreedyTriangle.shifted_base (h : GreedyTriangle F a b c) :
    (cost F 4 a)^2 + (cost F 4 b)^2 + (Fintype.card V+2-cost F 4 a-cost F 4 b)*cost F 4 c +
      (cost F 4 c-cost F 4 b) * (overlap F a b + 5 : ℝ) +
      shoreExtra F a b c ≤ totalCost F 4 + 2*cost F 4 c := by
  have hs : ∀ x ∈ common3 F a b c, cost F 4 c ≤ cost F 4 x := fun x hx =>
    h.third x (mem_inter.mpr ⟨(mem_outNbr F).mpr (mem_common3.mp hx).1,
      (mem_outNbr F).mpr (mem_common3.mp hx).2.1⟩)
  simpa only [sub_self,mul_zero,add_zero] using h.nested_with hs

theorem GreedyTriangle.shifted_common (h : GreedyTriangle F a b c)
    (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G) :
    3 * ((cost F 4 a)^2 + (cost F 4 b)^2 + (Fintype.card V+2-cost F 4 a-cost F 4 b)*cost F 4 c +
      (cost F 4 c-cost F 4 b) * (overlap F a b + 5 : ℝ) + shoreExtra F a b c) +
      (common3 F a b c).card * (5*(Fintype.card V+2 : ℝ) -
        3*(cost F 4 a+cost F 4 b+cost F 4 c)-((missesThree F a b c).card+5 : ℝ)-3*cost F 4 c) ≤
    3 * (totalCost F 4 + 2*cost F 4 c) := by
  let s := (5*(Fintype.card V+2 : ℝ) - ((missesThree F a b c).card+5 : ℝ))/3 -
    (cost F 4 a+cost F 4 b+cost F 4 c)
  have hs : ∀ x ∈ common3 F a b c, s ≤ cost F 4 x := by
    intro x hx
    obtain ⟨ax,bx,cx⟩ := mem_common3.mp hx
    unfold s
    linarith only [h.toAnchorTriple.shifted_four crit pair le ax bx cx]
  have pay := h.nested_with hs
  unfold s at pay
  linarith only [pay]

theorem GreedyTriangle.last_bound (h : GreedyTriangle F a b c)
    (low : totalCost F 4 < 0.398 * (Fintype.card V : ℝ)^2) :
    20 * cost F 4 c < 11 * (Fintype.card V : ℝ) := by
  by_contra! bad
  linarith only [low,h.base,
    mul_nonneg (sub_nonneg.mpr bad) (show 0 ≤ (Fintype.card V : ℝ) - (cost F 4 a + cost F 4 b) from sub_nonneg.mpr h.room.le),
    sq_nonneg (cost F 4 a - 0.275*(Fintype.card V : ℝ)),
    sq_nonneg (cost F 4 b - 0.275*(Fintype.card V : ℝ)),sq_nonneg (Fintype.card V : ℝ)]

end Erdos917
