import Erdos917.GradeSubtest
import Erdos917.GradeMargin

/-!
# Allowing a small number of uncertified positions in each restriction
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y] {M N : Y → Finset X} {A : Y → Prop}
  {p j n m g : ℕ} {t w J D : ℝ}

noncomputable def missedMarks (N M : Y → Finset X) : ℝ :=
  ∑ y, (((N y).card:ℝ)-(M y).card)

noncomputable def gain (N : Y → Finset X) (t w : ℝ) (y : Y) : ℝ :=
  (2*t-t^2)*(N y).card-w*((Fintype.card X:ℝ)-(N y).card)

omit [Fintype X] in
theorem count_discrepancy (sub : ∀ y, M y ⊆ N y) (S : Finset Y) :
    (↑(∑ y ∈ S, (N y).card):ℝ) - (∑ y ∈ S, (M y).card) ≤ missedMarks N M := by
  unfold missedMarks
  push_cast
  rw [← sum_sub_distrib]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ =>
    sub_nonneg.mpr (by exact_mod_cast card_le_card (sub y)))

omit [Fintype Y] in
theorem gain_on (N : Y → Finset X) (S : Finset Y) (t w : ℝ) :
    (∑ y ∈ S, gain N t w y) =
      (2*t-t^2)*(∑ y ∈ S, ((N y).card:ℝ)) -
      w*((Fintype.card X:ℝ)*S.card - ∑ y ∈ S, ((N y).card:ℝ)) := by
  unfold gain
  rw [sum_sub_distrib,← mul_sum,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,
    mul_comm (S.card:ℝ)]

omit [Fintype Y] in
theorem count_in_rect (M : Y → Finset X) (S : Finset Y) :
    (∑ y ∈ S, (M y).card) ≤ Fintype.card X * S.card := by
  have le := sum_le_sum (s := S) (fun y _ => card_le_univ (M y))
  rwa [sum_const,smul_eq_mul,Nat.mul_comm] at le

theorem Subtest.loss (test : Subtest M A p j n m) (sub : ∀ y, M y ⊆ N y)
    (ha : 0 < Fintype.card X) (hb : Fintype.card Y ≤ Fintype.card X)
    (hg : 1 ≤ g) (pmax : (p:ℝ) ≤ w*Fintype.card X) (ww : w ≤ 1)
    (jmax : (j:ℝ) ≤ J*Fintype.card X) (jj : J ≤ 2)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) (S : Finset Y) (ok : ∀ y ∈ S, A y) :
    (∑ y ∈ S, gain N t w y) ≤ t^2*J*(Fintype.card X:ℝ)^2 +
      allowance (Fintype.card X) g n m + 2*missedMarks N M := by
  have k := (test S ok).direction (count_in_rect M S) ha
    ((card_le_univ S).trans hb) hg pmax ww jmax jj t0 t1
  have err := count_discrepancy sub S
  have lo : (↑(∑ y ∈ S, (M y).card):ℝ) ≤ (∑ y ∈ S, (N y).card) := by
    exact_mod_cast (sum_le_sum (s := S) (fun y _ => card_le_card (sub y)))
  have v := mul_le_mul_of_nonneg_right
    (show 2*t-t^2+w ≤ 2 by linarith only [ww,sq_nonneg (1-t)]) (sub_nonneg.mpr lo)
  rw [gain_on]
  push_cast at k err v
  linarith only [k,err,v]


end Erdos917.ColumnElim
