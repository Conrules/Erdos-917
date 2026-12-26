import Erdos917.CoverSum
import Erdos917.PrivateUnion

/-!
# A family of quadratic bounds from private observers

Sum the tangent bound over the cover. Both the cover and its
matched observers may be empty. The shore demand is controlled
for every nonnegative slope, including on shores of size at most two.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x : V}
    {A I : Finset V} {m i q : ℕ}

omit [Fintype V] in
theorem collect_cover {p r B : ℝ} (s : MaxStable G A I) (le : F ≤ G)
    (size : (A \ I).card = m) (nonneg : 0 ≤ B)
    (pay : ∀ x ∈ A \ I, 2*r*m*(((A.filter (F.Adj x)).card : ℝ) +
      (I.filter (F.Adj x)).card) ≤ 2*r*m*p + B) :
    2*r * internalArcs F A ≤ 2*r*m*p + B := by
  rw [s.cover_sum le]
  by_cases empty : A \ I = ∅
  · rw [empty,card_empty] at size
    rw [empty,sum_empty,← size]
    simpa using nonneg
  have pos : (0 : ℝ) < m := Nat.cast_pos.mpr
    (size ▸ card_pos.mpr (nonempty_iff_ne_empty.mpr empty))
  have e := sum_le_sum pay
  rw [← mul_sum,sum_const,nsmul_eq_mul,size] at e
  apply (mul_le_mul_iff_right₀ pos).mp
  linarith only [e]

theorem shore_margin (F : SimpleGraph V) (a b c : V) :
    ((shore F a b c).card : ℝ) + 4 ≤ cost F 4 a := by
  have sub : shore F a b c ⊆ absent F a := fun _ hx =>
    (mem_absent F).mpr ((mem_shore F).mp hx).2.1
  have e : (shore F a b c).card ≤ lack F a := card_le_card sub
  unfold cost
  exact_mod_cast Nat.add_le_add_right e 4

theorem MaxStable.observer_cover (s : MaxStable G (shore F a b c) I)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G)
    (minimum : ∀ z ∈ shore F a b c, cost F 4 a ≤ cost F 4 z)
    (size : (shore F a b c \ I).card = m) (r : ℝ) :
    2*r * internalArcs F (shore F a b c) ≤
    2*r*m*(cost F 4 a - (shore F a b c).card + m) +
      (r^2*m^2 + (cost F 4 a - (shore F a b c).card + m)^2 +
      4*extraCost F (shore F a b c) (cost F 4 a)) := by
  have zero : 0 ≤ extraCost F (shore F a b c) (cost F 4 a) :=
    sum_nonneg fun z hz => sub_nonneg.mpr (minimum z hz)
  apply collect_cover s le size (by positivity)
  intro x hx
  have len : (m : ℝ) + I.card = (shore F a b c).card := by
    rw [← size]
    exact_mod_cast card_sdiff_add_card_eq_card s.sub
  obtain ⟨lo,hi⟩ := neighbor_difference F s.sub x
  rw [size] at hi
  have e := s.observer_sum t crit nar le minimum (mem_sdiff.mp hx).1
  rw [show ((shore F a b c).filter (F.Adj x)).card + (I.card : ℝ) - cost F 4 a =
    ((shore F a b c).filter (F.Adj x)).card -
    (cost F 4 a - (shore F a b c).card + m) by linarith only [len]] at e
  have better : ((m : ℝ)) ≤ cost F 4 a - (shore F a b c).card + m := by
    linarith only [shore_margin F a b c]
  linarith only [observer_tangent lo (hi.trans (add_le_add_right better _)) e r m]

theorem ShoreData.small_joint (s : ShoreData G F a A m i q) (small : A.card < 3)
    (margin : (A.card : ℝ) + 4 ≤ cost F 4 a) :
    (A.card : ℝ) + q - m ≤ cost F 4 a - A.card + m := by
  have size : (q : ℝ) + m ≤ A.card := by exact_mod_cast s.size
  have bound : (A.card : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ small
  linarith only [size,bound,margin,Nat.cast_nonneg (α := ℝ) m]

end Erdos917
