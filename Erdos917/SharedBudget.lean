import Erdos917.SharedGroup

/-!
# Greedy accounting with the two selected exterior sets

The first set lies in the first missing neighborhood. The second
belongs to the first retained neighborhood but misses the second
anchor. Each set is disjoint from its corresponding shore. This
keeps both excesses available in addition to the three shore terms.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V} {P Q : Finset V}

theorem SharedGroup.nonneg (s : SharedGroup G F a b c P Q) (h : GreedyTriangle F a b c) :
    0 ≤ extraCost F P (cost F 4 a) + extraCost F Q (cost F 4 b) :=
  add_nonneg (sum_nonneg fun x _ => sub_nonneg.mpr (h.first x))
    (sum_nonneg fun x hx => sub_nonneg.mpr (h.second _ ((mem_outNbr F).mpr (s.right x hx).1)))

theorem SharedGroup.square (s : SharedGroup G F a b c P Q) (h : GreedyTriangle F a b c) :
    let v := (P.card : ℝ)+Q.card
    v*(3*v/2+(reached G F c a b).card-cost F 4 b) ≤
      extraCost F P (cost F 4 a) + extraCost F Q (cost F 4 b) := by
  dsimp only
  have lp := sum_le_sum (s := P) fun p hp => s.priceP p hp
  have lq := sum_le_sum (s := Q) fun p hp => s.priceQ p hp
  rw [sum_const,nsmul_eq_mul] at lp lq
  rw [extraCost_eq,extraCost_eq]
  linarith only [lp,lq,sq_nonneg ((P.card : ℝ)-Q.card),
    mul_le_mul_of_nonneg_left (h.first b) (Nat.cast_nonneg (α := ℝ) P.card)]

theorem SharedGroup.nested (s : SharedGroup G F a b c P Q) (h : GreedyTriangle F a b c) :
    (cost F 4 a)^2 + (cost F 4 b)^2 + (Fintype.card V-cost F 4 a-cost F 4 b)*cost F 4 c +
      (cost F 4 c-cost F 4 b) * (overlap F a b + 5 : ℝ) +
      extraCost F (outNbr F a ∩ outNbr F b) (cost F 4 c) +
      (extraCost F (shore F a b c) (cost F 4 a) + extraCost F (shore F b a c) (cost F 4 b)) +
      (extraCost F P (cost F 4 a) + extraCost F Q (cost F 4 b)) ≤ totalCost F 4 := by
  have sepA : Disjoint (shore F a b c) P :=
    disjoint_left.mpr fun p hp hq => (s.left p hq).2 hp
  have sepB : Disjoint (shore F b a c) Q :=
    disjoint_left.mpr fun p hp hq => (s.right p hq).2.2 hp
  have first := extra_nested (S := univ) (F := F) (fun x _ => h.first x)
    (subset_univ (shore F a b c ∪ P)) (subset_univ (outNbr F a))
    (disjoint_left.mpr fun p hp hy => (mem_union.mp hp).elim
      (fun e => ((mem_shore F).mp e).2.1 ((mem_outNbr F).mp hy))
      (fun e => (s.left p e).1 ((mem_outNbr F).mp hy))) (cost F 4 b)
  have next : shore F b a c ∪ Q ⊆ outNbr F a :=
    fun p hp => (mem_outNbr F).mpr ((mem_union.mp hp).elim
      (fun e => ((mem_shore F).mp e).2.2.1) (fun e => (s.right p e).1))
  have second := extra_nested h.second next
    (show outNbr F a ∩ outNbr F b ⊆ outNbr F a from inter_subset_left)
    (disjoint_left.mpr fun p hp hy => (mem_union.mp hp).elim
      (fun e => ((mem_shore F).mp e).2.1 ((mem_outNbr F).mp (mem_inter.mp hy).2))
      (fun e => (s.right p e).2.1 ((mem_outNbr F).mp (mem_inter.mp hy).2))) (cost F 4 c)
  have split {A B : Finset V} (d : Disjoint A B) (r : ℝ) :
      extraCost F (A ∪ B) r = extraCost F A r + extraCost F B r := sum_union d
  rw [split sepA] at first
  rw [split sepB] at second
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

theorem SharedGroup.nested_with (w : SharedGroup G F a b c P Q) (h : GreedyTriangle F a b c) {s : ℝ}
    (hs : ∀ x ∈ common3 F a b c, s ≤ cost F 4 x) :
    (cost F 4 a)^2 + (cost F 4 b)^2 + (Fintype.card V+2-cost F 4 a-cost F 4 b)*cost F 4 c +
      (cost F 4 c-cost F 4 b) * (overlap F a b + 5 : ℝ) +
      (common3 F a b c).card * (s-cost F 4 c) +
      shoreExtra F a b c + (extraCost F P (cost F 4 a) + extraCost F Q (cost F 4 b)) ≤ totalCost F 4 + 2*cost F 4 c := by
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
  linarith only [w.nested h,pay,non]

end Erdos917
