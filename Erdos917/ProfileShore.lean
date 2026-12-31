import Erdos917.ProfileLayer

/-!
# Two finite families of bridge tests on one shore
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open ColumnElim

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  {a q β w α D : ℝ} {N : Y → Finset X} {H : Y → Finset Z}
  {u : Y → ℝ} {seen : Y → Prop} {loss : Z → ℝ}

/-- X is the largest part, Y is the shore under consideration, Z is
the opposite shore, N and H are the two sets of neighbors of each y.
The errors can be larger at some centers than at others. -/
structure Shore (N : Y → Finset X) (H : Y → Finset Z)
    (a q β w : ℝ) (u : Y → ℝ) (seen : Y → Prop) : Prop where
  baseSize : (Fintype.card X:ℝ) = a
  sideSize : (Fintype.card Y:ℝ) = a*(1+q-β)
  farSize : (Fintype.card Z:ℝ) = a*(q+β)
  edge : ∀ y, ((N y).card:ℝ) = a*(1-q*u y)
  degree : ∀ y, a*q*(1+u y) ≤ ((H y).card:ℝ)
  centers : ∃ loss : Z → ℝ,
    (∀ z, Allows N (fun y => seen y ∧ z ∈ H y) w (q+β+w) (loss z)) ∧
    (∑ z, loss z) ≤ a^3*q^2*(1/6710886400)
  large : ∃ D : ℝ,
    Allows N (fun y => seen y ∧ β < q*(1+u y)) w w D ∧
    D ≤ a^2*q*(1/6710886400)

theorem Shore.nonneg (s : Shore N H a q β w u seen)
    (ha : 0 < a) (hq : 0 < q) (y : Y) : 0 ≤ u y := by
  have le : ((N y).card:ℝ) ≤ Fintype.card X := by exact_mod_cast card_le_univ (N y)
  rw [s.edge,s.baseSize] at le
  apply le_of_mul_le_mul_left _ (mul_pos ha hq)
  linarith only [le]

theorem Shore.smaller (s : Shore N H a q β w u seen)
    (ha : 0 < a) (le : q ≤ β) : Fintype.card Y ≤ Fintype.card X := by
  have r := mul_le_mul_of_nonneg_left le ha.le
  have h : (Fintype.card Y:ℝ) ≤ Fintype.card X := by
    rw [s.baseSize,s.sideSize]
    linarith only [r]
  exact_mod_cast h

theorem Shore.center_test (s : Shore N H a q β w u seen)
    (ha : 0 < a) (hq : 0 < q) (qh : q ≤ 1/2) (le : q ≤ β)
    (v : q+β ≤ 1) (ww : w ≤ 1)
    (a0 : 1/20 ≤ α) (a1 : α ≤ 2) :
    (∑ y, 1/a * tested seen (fun i => (1+u i)*benefit α q w (u i)) y) ≤
      α^2*((q+β)*(q+β+w) + 1/16777216) := by
  obtain ⟨loss,all,fee⟩ := s.centers
  have bound := sum_le_sum (s := univ) fun z _ =>
    benefit_sum (all z) s.baseSize ha (s.smaller ha le) s.edge hq qh ww
      (by linarith only [v,ww]) a0 a1
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at bound
  have low := center_lower (fun y => benefit α q w (u y))
    (fun y => le_max_right _ _) seen ha hq s.degree
  rw [← Finset.mul_sum]
  exact center_finish ha hq a0 s.farSize fee (low.trans bound)

theorem Shore.outside_test (s : Shore N H a q β w u seen)
    (ha : 0 < a) (hq : 0 < q) (qh : q ≤ 1/2) (le : q ≤ β)
    (ww : w ≤ 1) (a0 : 1/20 ≤ α) (a1 : α ≤ 2) :
    (∑ y, 1/a * tested seen
      (fun i => external q β (u i) (benefit α q w (u i))) y) ≤
      α^2*(q*w+1/16777216) := by
  obtain ⟨D,all,fee⟩ := s.large
  have bound := benefit_sum all s.baseSize ha (s.smaller ha le) s.edge hq qh ww
    (by linarith only [ww]) a0 a1
  rw [← Finset.mul_sum]
  apply outside_finish ha hq a0 fee
  simpa only [tested,external,ite_and] using bound

theorem Shore.fit (s : Shore N H a q β w u seen)
    (ha : 0 < a) (hq : 0 < q) (qh : q ≤ 1/2) (le : q ≤ β)
    (v : q+β ≤ 1) (ww : w ≤ 1) : Fits q β w (fun _ => 1/a) u seen := by
  refine ⟨fun _ => by positivity,s.nonneg ha hq,?_,fun _ =>
    s.center_test ha hq qh le v ww,fun _ => s.outside_test ha hq qh le ww⟩
  rw [sum_const,card_univ,nsmul_eq_mul,s.sideSize]
  field_simp

end Erdos917.Profile
