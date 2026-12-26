import Erdos917.GreedyPair
import Erdos917.Internal

/-!
# Successive reference costs on nested neighborhoods

The surplus over the greedy baseline can be recovered on each
shore and on the triple common neighborhood separately.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {F G : SimpleGraph V} {a b c : V}

structure GreedyTriangle (F : SimpleGraph V) (a b c : V) : Prop extends AnchorTriple F a b c where
  first : ∀ x, cost F 4 a ≤ cost F 4 x
  second : ∀ x ∈ outNbr F a, cost F 4 b ≤ cost F 4 x
  third : ∀ x ∈ outNbr F a ∩ outNbr F b, cost F 4 c ≤ cost F 4 x
  room : cost F 4 a + cost F 4 b < Fintype.card V

theorem greedy_triangle (F : SimpleGraph V) (pos : 0 < (Fintype.card V : ℝ))
    (low : totalCost F 4 < 0.5 * (Fintype.card V : ℝ)^2) :
    ∃ a b c, GreedyTriangle F a b c := by
  obtain ⟨a,b,ab,first,second,room⟩ := cheap_pair F pos low
  have count : 0 < ((outNbr F a ∩ outNbr F b).card : ℝ) := by
    linarith only [common_four F a b,room]
  obtain ⟨c,hc,third⟩ := exists_min_image (outNbr F a ∩ outNbr F b) (cost F 4)
    (card_pos.mp (by exact_mod_cast count))
  obtain ⟨ac,bc⟩ := mem_inter.mp hc
  exact ⟨a,b,c,⟨⟨ab,(mem_outNbr F).mp ac,(mem_outNbr F).mp bc⟩,first,second,third,room⟩⟩

theorem extra_nested {S A B : Finset V} {r : ℝ}
    (small : ∀ x ∈ S, r ≤ cost F 4 x)
    (ha : A ⊆ S) (hb : B ⊆ S) (dis : Disjoint A B) (s : ℝ) :
    extraCost F A r + extraCost F B s + B.card*(s-r) ≤ extraCost F S r := by
  have sub : extraCost F (A ∪ B) r ≤ extraCost F S r :=
    sum_le_sum_of_subset_of_nonneg (union_subset ha hb) fun x hx _ => sub_nonneg.mpr (small x hx)
  have eq : extraCost F (A ∪ B) r = extraCost F A r + extraCost F B r :=
    sum_union dis
  rw [eq,extraCost_eq F B] at sub
  rw [extraCost_eq F B]
  linarith only [sub]

noncomputable def shoreExtra (F : SimpleGraph V) (a b c : V) :=
  extraCost F (shore F a b c) (cost F 4 a) + extraCost F (shore F b a c) (cost F 4 b) +
    extraCost F (shore F c a b) (cost F 4 c)

theorem GreedyTriangle.bc_cost (h : GreedyTriangle F a b c) : cost F 4 b ≤ cost F 4 c :=
  h.second _ ((mem_outNbr F).mpr h.ac)

theorem GreedyTriangle.nested (h : GreedyTriangle F a b c) :
    (cost F 4 a)^2 + (cost F 4 b)^2 + (Fintype.card V-cost F 4 a-cost F 4 b)*cost F 4 c +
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
  unfold totalCost
  linarith only [first,second,
    mul_le_mul_of_nonneg_right (degree_four F a) (sub_nonneg.mpr (h.first b)),
    mul_le_mul_of_nonneg_right (common_four F a b) (sub_nonneg.mpr h.bc_cost)]

theorem GreedyTriangle.base (h : GreedyTriangle F a b c) :
    (cost F 4 a)^2 + (cost F 4 b)^2 + (Fintype.card V-cost F 4 a-cost F 4 b)*cost F 4 c ≤
    totalCost F 4 := by
  have non : 0 ≤ extraCost F (outNbr F a ∩ outNbr F b) (cost F 4 c) :=
    sum_nonneg fun x hx => sub_nonneg.mpr (h.third x hx)
  have pa : 0 ≤ extraCost F (shore F a b c) (cost F 4 a) :=
    sum_nonneg fun x _ => sub_nonneg.mpr (h.first x)
  have pb : 0 ≤ extraCost F (shore F b a c) (cost F 4 b) := sum_nonneg fun x hx =>
    sub_nonneg.mpr (h.second x ((mem_outNbr F).mpr ((mem_shore F).mp hx).2.2.1))
  linarith only [h.nested,non,pa,pb]

theorem GreedyTriangle.strong (h : GreedyTriangle F a b c)
    (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G) :
    (cost F 4 a)^2 + (cost F 4 b)^2 + (Fintype.card V-cost F 4 a-cost F 4 b)*cost F 4 c +
      (common3 F a b c).card * (1.6*Fintype.card V-(cost F 4 a+cost F 4 b)-2*cost F 4 c) +
      shoreExtra F a b c ≤ totalCost F 4 := by
  let s := 1.6*Fintype.card V-(cost F 4 a+cost F 4 b)-cost F 4 c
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
    linarith only [h.toAnchorTriple.four_cost crit nar le ax bx cx]
  unfold s at pay non
  unfold shoreExtra
  linarith only [h.nested,pay,non]

end Erdos917
