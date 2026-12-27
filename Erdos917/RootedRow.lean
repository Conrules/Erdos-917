import Erdos917.RootedCharge

/-!
# An inverse product bound for a single row of a neighborhood
-/

namespace Erdos917.Rooted
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {H : Finset V} {v a : V}

noncomputable def weight (G F : SimpleGraph V) (H : Finset V) (a y : V) : ℝ :=
  deg F H y^2 / (scale G (within F H y)*scale G (within F H a))

theorem weight_nonneg (G F : SimpleGraph V) (H : Finset V) (a y : V) :
    0 ≤ weight G F H a y :=
  div_nonneg (sq_nonneg _) (mul_nonneg (scale_pos _ _).le (scale_pos _ _).le)

theorem sum_degrees_le (F : SimpleGraph V) (H : Finset V) (a : V) :
    ∑ y ∈ within F H a, deg F H y ≤ (H.card : ℝ)^2 := by
  have b := sum_le_sum (s:=within F H a) fun y _ => deg_le F H y
  rw [sum_const,nsmul_eq_mul] at b
  rw [sq]
  exact b.trans (mul_le_mul_of_nonneg_right (deg_le F H a) (Nat.cast_nonneg _))

variable [Fintype V]

theorem row_bound (crit : EdgeCritical G 5) (le : F ≤ G)
    (sub : H ⊆ outNbr G v) (ha : a ∈ H) :
    (∑ y ∈ within F H a, weight G F H a y) ≤ (H.card : ℝ)^2 := by
  let A := within F H a
  have h := (width_bound G A).mono (show within G A a ⊆ A from filter_subset _ _)
  have b := hits_bound h H v
  have c := sum_le_sum (s:=A) fun _ hy => weighted_charge crit le sub ha hy
  rw [sum_add_distrib] at c
  have d := sum_degrees_le F H a
  unfold weight
  simp_rw [← div_div]
  rw [← sum_div]
  apply (div_le_iff₀ (scale_pos _ _)).mpr
  change _ ≤ _ * ((width G A : ℝ)+2)
  unfold A at *
  linarith only [c,b,d,sq_nonneg (H.card : ℝ)]

end Erdos917.Rooted
