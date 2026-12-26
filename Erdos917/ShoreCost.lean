import Erdos917.Internal
import Erdos917.Threshold

/-!
# A common accounting identity on one shore

Count the missing pairs to the three shores and to the triple common
neighborhood. The square term cancels the internal diagonal of the
product of thresholds.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (F : SimpleGraph V)

omit [Fintype V] in
theorem holes_disjoint (A : Finset V) {B C : Finset V} (dis : Disjoint B C) :
    holes F A (B ∪ C) = holes F A B + holes F A C := by
  rw [holes,holes,holes,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold lackIn
  rw [filter_union,card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _))]

theorem holes_cost (A : Finset V) {B C D : Finset V}
    (ab : Disjoint A B) (ac : Disjoint A C) (ad : Disjoint A D)
    (bc : Disjoint B C) (bd : Disjoint B D) (cd : Disjoint C D) :
    (holes F A A : ℝ) + holes F A B + holes F A C + holes F A D ≤
      ∑ x ∈ A, cost F 4 x := by
  have raw : holes F A (A ∪ B ∪ C ∪ D) ≤ holes F A univ :=
    holes_mono le_rfl (Subset.refl A) (subset_univ _)
  rw [holes_disjoint F A (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨ad,bd⟩,cd⟩),
    holes_disjoint F A (disjoint_union_left.mpr ⟨ac,bc⟩),holes_disjoint F A ab] at raw
  refine le_trans (b := ((holes F A univ : ℕ) : ℝ)) (by exact_mod_cast raw) ?_
  rw [holes,Nat.cast_sum]
  refine sum_le_sum fun x _ => ?_
  change (lack F x : ℝ) ≤ (lack F x : ℝ) + 4
  linarith

theorem shore_cost (a b c : V) :
    (holes F (shore F a b c) (shore F a b c) : ℝ) +
      holes F (shore F a b c) (shore F b a c) +
      holes F (shore F a b c) (shore F c a b) +
      holes F (shore F a b c) (common3 F a b c) ≤
    ∑ x ∈ shore F a b c, cost F 4 x := by
  apply holes_cost <;> apply Finset.disjoint_left.mpr <;> intro x hx hy <;>
    simp only [mem_shore,mem_common3] at hx hy <;> tauto

variable {F} {G : SimpleGraph V} {a b c : V}

theorem AnchorTriple.shore_payment (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) :
    threshold F a b c * (thresholds F a b c + 2 * (common3 F a b c).card)
        - (cost F 4 a)^2 ≤
      4 * (extraCost F (shore F a b c) (cost F 4 a) + internalArcs F (shore F a b c)) := by
  have pair := t.swap.charge_opposite crit nar le
  rw [threshold_swap F a c b,shore_swap F a c b] at pair
  rw [thresholds,extraCost_eq,internalArcs]
  linarith only [shore_cost F a b c,t.charge_opposite crit nar le,pair,
    t.charge_common crit nar le,threshold_square F a b c]

/-- Multiply by the common four-clique excess to pay for all internal edges. -/
theorem AnchorTriple.weighted_payment (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G)
    (minimum : ∀ z ∈ shore F a b c, cost F 4 a ≤ cost F 4 z)
    {d w : ℝ} (cap : cost F 4 a ≤ d) (pos : 0 < w)
    (hw : w ≤ 1.6*Fintype.card V-(cost F 4 a+cost F 4 b+cost F 4 c)-d) :
    w * (threshold F a b c * (thresholds F a b c + 2 * (common3 F a b c).card)
        - (cost F 4 a)^2) ≤
      4*(w+2*d) * extraCost F (shore F a b c) (cost F 4 a) := by
  linarith only [mul_le_mul_of_nonneg_left (t.shore_payment crit nar le) pos.le,
    t.internal_payment crit nar le minimum cap hw]

end Erdos917
