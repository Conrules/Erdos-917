import Erdos917.JointPayment
import Erdos917.ShiftedShore

/-!
# A stronger quadratic upper bound on the demand of each shore

The existence of a private witness inside the cover reduces the
possible degree of at least one member of the cover. The estimate
below accounts for this reduction jointly with the exterior terms.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}
    {m i q : ℕ} {A : Finset V}

theorem ShoreData.squares (h : ShoreData G F a A m i q) (le : F ≤ G)
    (bin : ∃ g, BinaryOn G A g) :
    (A.card-m)*(A.card-m) + (A.card-q)*(A.card-q) ≤
      holes F A A + holes F A (absent F a \ A) + 4*A.card := by
  obtain ⟨g,binary⟩ := bin
  by_cases big : 3 ≤ A.card
  · obtain ⟨I,s,eq⟩ := h.exactCover big
    have count := card_sdiff_add_card_eq_card s.sub
    rw [show A.card-m = I.card by omega]
    rcases le_or_gt (A.card-q) m with small | large
    · have pay := s.two_squares binary le
      rw [eq] at pay
      have bound := Nat.mul_le_mul small small
      omega
    obtain ⟨T,t,size⟩ := h.realized big large
    have pay := t.two_squares s binary le
    rw [size] at pay
    omega
  have p : A.card * A.card ≤ 2 * A.card := Nat.mul_le_mul_right _ (by omega)
  have u := Nat.mul_le_mul (Nat.sub_le A.card m) (Nat.sub_le A.card m)
  have v := Nat.mul_le_mul (Nat.sub_le A.card q) (Nat.sub_le A.card q)
  omega

theorem ShoreData.joint_estimate {m i q : ℕ} (h : ShoreData G F a (shore F a b c) m i q)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G) :
    (holes F (shore F a b c) (shore F b a c) : ℝ) +
      holes F (shore F a b c) (shore F c a b) + (common3 F a b c).card * (q : ℝ) +
      ((shore F a b c).card - (q : ℝ)) * ((shore F a b c).card - (q : ℝ) - m) -
      (shore F a b c).card * (cost F 4 a - (shore F a b c).card) ≤
    extraCost F (shore F a b c) (cost F 4 a) +
      m * ((shore F a b c).card + (q : ℝ) - m) := by
  let A := shore F a b c
  have bound : (↑(A.card-m : ℕ) : ℝ) * ↑(A.card-m : ℕ) +
      (↑(A.card-q : ℕ) : ℝ) * ↑(A.card-q : ℕ) ≤
      holes F A A + (holes F A (exterior F a b c) : ℝ) + 4*A.card := by
    exact_mod_cast h.squares le ((shore_anchors t.ab t.ac t.bc).binary crit le nar)
  have size : q + m ≤ A.card := h.size
  rw [Nat.cast_sub (show m ≤ A.card by omega),Nat.cast_sub (show q ≤ A.card by omega)] at bound
  have touch : (q : ℝ) * (common3 F a b c).card ≤ holes F A (common3 F a b c) := by
    exact_mod_cast h.touch_lower t crit nar le
  rw [extraCost_eq]
  unfold A at bound touch
  linarith only [bound,touch,shore_extended F a b c]

end Erdos917
