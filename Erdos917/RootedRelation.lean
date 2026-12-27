import Erdos917.ArcCount

/-!
# A finite bound for a symmetric relation

Count the diagonal. If a set with no two distinct related elements
has size at most m, the total number of related ordered pairs times m
dominates the square of the size of the entire set.
-/

namespace Erdos917.Rooted
open Finset
open scoped Classical

variable {V : Type*}

noncomputable def near (R : V → V → Prop) (S : Finset V) (x : V) :=
  S.filter (R x)

noncomputable def volume (R : V → V → Prop) (S : Finset V) : ℝ :=
  ∑ x ∈ S, ((near R S x).card : ℝ)

theorem volume_nonneg (R : V → V → Prop) (S : Finset V) : 0 ≤ volume R S :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem remove_near (R : V → V → Prop) (S : Finset V) (x : V)
    (small : ∀ y ∈ S, (near R S x).card ≤ (near R S y).card) :
    ((near R S x).card : ℝ)^2 + volume R (S \ near R S x) ≤ volume R S := by
  let A := near R S x
  have sub : A ⊆ S := filter_subset _ _
  have first : (A.card : ℝ)^2 ≤ ∑ y ∈ A, ((near R S y).card : ℝ) := by
    have h := sum_le_sum (s := A) fun y hy =>
      Nat.cast_le (α := ℝ) |>.mpr (small y (sub hy))
    rw [sum_const,nsmul_eq_mul] at h
    exact (sq _).le.trans h
  have last : volume R (S \ A) ≤ ∑ y ∈ S \ A, ((near R S y).card : ℝ) := by
    apply sum_le_sum
    intro y _
    exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sdiff_subset))
  unfold volume
  rw [← sum_sdiff sub (f := fun y => ((near R S y).card : ℝ))]
  exact (add_comm _ _).le.trans (add_le_add last first)

theorem square_step {a b k s t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t)
    (low : b^2 ≤ k*t) (enough : a^2+t ≤ s) : (a+b)^2 ≤ (k+1)*s := by
  have room := mul_le_mul_of_nonneg_left enough (show 0 ≤ k+1 by positivity)
  have cross : 2*a*b ≤ k*a^2+t := by
    rcases eq_or_lt_of_le hk with zero | pos
    · rw [← zero,zero_mul] at low
      have eq : b = 0 := sq_eq_zero_iff.mp (le_antisymm low (sq_nonneg _))
      rw [eq,← zero]
      linarith only [ht]
    apply le_of_mul_le_mul_left _ pos
    linarith only [low,sq_nonneg (k*a-b)]
  linarith only [low,room,cross]

end Erdos917.Rooted
