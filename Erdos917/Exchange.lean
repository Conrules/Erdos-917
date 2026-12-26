import Erdos917.EdgeLoss

/-!
# Moving a degree weight across the overlap count

The unweighted row loss and the number of arcs on nonneighbors have
the same sum. With a degree weight the exact correction is half the
sum of squared differences on ordered nonedges.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (F : SimpleGraph V)

theorem inside_holes (x : V) :
    insideArcs F x + holes F (absent F x) (absent F x) = lack F x ^ 2 := by
  let C := absent F x
  have eq : ((arcs F).filter fun e => x ∈ absent F e.1 ∩ absent F e.2) =
      ((C ×ˢ C).filter (fun e => F.Adj e.1 e.2)) := by
    ext p
    simp only [arcs,mem_filter,mem_univ,true_and,mem_product,mem_inter,C,mem_absent]
    exact ⟨fun h => ⟨⟨mt Adj.symm h.2.1,mt Adj.symm h.2.2⟩,h.1⟩,
      fun h => ⟨h.2,mt Adj.symm h.1.1,mt Adj.symm h.1.2⟩⟩
  unfold insideArcs
  rw [eq,holes_card,card_filter_add_card_filter_not,card_product,sq]
  rfl

theorem absent_holes (x : V) :
    rowLoss F x + holes F (absent F x) (absent F x) =
      ∑ y ∈ absent F x, lack F y := by
  rw [rowLoss_eq,holes_reverse F (outNbr F x)]
  unfold holes
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  have part : outNbr F x ∪ absent F x = univ := by
    ext z
    simp [or_not]
  have sep : Disjoint (outNbr F x) (absent F x) :=
    disjoint_left.mpr fun _ h k => (mem_absent F).mp k ((mem_outNbr F).mp h)
  have eq : lack F y = lackIn F (outNbr F x ∪ absent F x) y := by rw [part]; rfl
  rw [eq]
  unfold lackIn
  rw [filter_union,card_union_of_disjoint (sep.mono (filter_subset _ _) (filter_subset _ _))]

theorem row_exchange (x : V) :
    (rowLoss F x : ℝ) - insideArcs F x =
      ∑ y ∈ absent F x, (cost F 2 y - cost F 2 x) := by
  have eq : rowLoss F x + lack F x ^ 2 = insideArcs F x +
      ∑ y ∈ absent F x, lack F y := by
    have a := inside_holes F x
    have b := absent_holes F x
    omega
  have cast := congrArg Nat.cast (α := ℕ) (β := ℝ) eq
  push_cast at cast
  have simp_cost (x y : V) :
      cost F 2 y - cost F 2 x = (lack F y : ℝ) - lack F x := by unfold cost; ring
  simp_rw [simp_cost]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,show (absent F x).card = lack F x from rfl]
  linarith only [cast]

noncomputable def squaredGaps : ℝ :=
  ∑ x, ∑ y ∈ absent F x, (cost F 2 x - cost F 2 y)^2

theorem weighted_exchange (w : ℝ) :
    2 * (∑ x, (w - cost F 2 x) * (rowLoss F x : ℝ)) =
      2 * (∑ x, (w - cost F 2 x) * (insideArcs F x : ℝ)) + squaredGaps F := by
  let f (x y : V) := (w - cost F 2 x) * (cost F 2 y - cost F 2 x)
  have rev : (∑ x, ∑ y ∈ absent F x, f x y) = ∑ x, ∑ y ∈ absent F x, f y x :=
    sum_reverse (R := fun x y => ¬F.Adj x y) (fun _ _ h e => h e.symm) f
  have point (x y : V) : (cost F 2 x - cost F 2 y)^2 = f x y + f y x := by
    unfold f
    ring
  have pair : squaredGaps F = 2 * (∑ x, ∑ y ∈ absent F x, f x y) := by
    simp only [squaredGaps,point,sum_add_distrib,← rev,two_mul]
  have row (x : V) : (∑ y ∈ absent F x, f x y) =
      (w - cost F 2 x) * (rowLoss F x : ℝ) - (w - cost F 2 x) * insideArcs F x := by
    rw [← mul_sub,row_exchange,mul_sum]
  simp_rw [pair,row,sum_sub_distrib]
  ring

end Erdos917
