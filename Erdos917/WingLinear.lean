import Erdos917.Wing

/-!
# A linear cost on every triangle containing an edge

All constants account for finite losses, including the small shore
exception to the matching argument. The two endpoint thresholds
can be chosen independently.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {F G : SimpleGraph V} {a b c : V} {s t : ℝ}

theorem wing_threshold (c : V)
    (sa : s + 2 * overlap F a b + 8 ≤ cost F 2 a) :
    s - 2 * overlap F a c + 4 ≤
      2 * ((shore F a b c).card : ℝ) - lack F a := by
  have q : (lack F a : ℝ) ≤ (shore F a b c).card + 1 +
      (overlap F a b : ℝ) + overlap F a c := by exact_mod_cast shore_bound F a b c
  unfold cost at sa
  linarith only [sa,q]

theorem wing_truncated (c : V)
    (sa : s + 2 * overlap F a b + 8 ≤ cost F 2 a) :
    s - 2 * overlap F a c ≤ ((2 * (shore F a b c).card - lack F a : ℕ) : ℝ) := by
  have sub : (2 : ℝ) * (shore F a b c).card ≤
      ((2 * (shore F a b c).card - lack F a : ℕ) : ℝ) + lack F a := by
    norm_cast
    omega
  linarith only [wing_threshold c sa,sub]

theorem Narrow.wing_linear (nar : Narrow G F) (crit : EdgeCritical G 5) (le : F ≤ G)
    (ab : F.Adj a b) (ac : F.Adj a c) (bc : F.Adj b c)
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (sa : s + 2 * overlap F a b + 8 ≤ cost F 2 a)
    (tb : t + 2 * overlap F b a + 8 ≤ cost F 2 b) :
    s*t ≤ 4 * (crossLoss F a b : ℝ) +
      (2*t * overlap F a c + 2*s * overlap F b c) := by
  have A : 0 ≤ (overlap F a c : ℝ) := Nat.cast_nonneg _
  have B : 0 ≤ (overlap F b c : ℝ) := Nat.cast_nonneg _
  have D : 0 ≤ (crossLoss F a b : ℝ) := Nat.cast_nonneg _
  by_cases ha : s ≤ 2 * (overlap F a c : ℝ)
  · linarith only [mul_le_mul_of_nonneg_right ha ht,mul_nonneg hs B,D]
  by_cases hb : t ≤ 2 * (overlap F b c : ℝ)
  · linarith only [mul_le_mul_of_nonneg_right hb hs,mul_nonneg ht A,D]
  have big : 3 ≤ (shore F b a c).card := by
    have lt : 2 < ((shore F b a c).card : ℝ) := by
      linarith only [hb,wing_threshold c tb,Nat.cast_nonneg (α := ℝ) (lack F b)]
    exact_mod_cast lt
  have cost' : ((2 * (shore F a b c).card - lack F a : ℕ) : ℝ) *
      ((2 * (shore F b a c).card - lack F b : ℕ) : ℝ) ≤ 4 * (crossLoss F a b : ℝ) := by
    exact_mod_cast nar.cross_product crit le ab ac bc big
  have pay := (mul_le_mul (wing_truncated c sa) (wing_truncated c tb)
    (sub_nonneg.mpr (le_of_not_ge hb)) (Nat.cast_nonneg _)).trans cost'
  linarith only [pay,mul_nonneg A B]

variable (F a b)

/-- Contributions from neighbors common to the ordered pair. -/
noncomputable def innerLoss : ℝ :=
  ∑ z ∈ outNbr F a ∩ outNbr F b, (overlap F a z : ℝ)

theorem inner_budget :
    innerLoss F a b + crossLoss F a b ≤ (rowLoss F a : ℝ) := by
  unfold innerLoss
  rw [add_comm,← Nat.cast_sum]
  exact_mod_cast crossLoss_budget F a b

variable {F a b}

theorem Narrow.wing_total (nar : Narrow G F) (crit : EdgeCritical G 5) (le : F ≤ G)
    (ab : F.Adj a b) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (sa : s + 2 * overlap F a b + 8 ≤ cost F 2 a)
    (tb : t + 2 * overlap F b a + 8 ≤ cost F 2 b) :
    ((outNbr F a ∩ outNbr F b).card : ℝ) * (s*t) ≤
      (outNbr F a ∩ outNbr F b).card * (4 * (crossLoss F a b : ℝ)) +
      (2*t * innerLoss F a b + 2*s * innerLoss F b a) := by
  have h := sum_le_sum (s := outNbr F a ∩ outNbr F b) fun z hz =>
    nar.wing_linear crit le ab ((mem_outNbr F).mp (mem_inter.mp hz).1)
      ((mem_outNbr F).mp (mem_inter.mp hz).2) hs ht sa tb
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h
  unfold innerLoss
  rw [inter_comm (outNbr F b) (outNbr F a)]
  exact h

end Erdos917
