import Erdos917.ProfileShift

/-!
# A quantitative reserve in the two moment inequalities
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open ColumnElim

variable {X Y : Type*} [Fintype X] [Fintype Y]
  {a q β w α D t J ε : ℝ} {N : Y → Finset X}
  {u : Y → ℝ} {seen : Y → Prop}

variable {Z : Type*} [Fintype Z] {H : Y → Finset Z}

structure Reserve {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (N : Y → Finset X) (H : Y → Finset Z)
    (a q β w ε : ℝ) (u : Y → ℝ) (seen : Y → Prop) : Prop
    extends Shore N H a q β w u seen where
  center_room : ∃ loss : Z → ℝ,
    (∀ z, Allows N (fun y => seen y ∧ z ∈ H y) w (q+β+w) (loss z)) ∧
    (∑ z, (loss z+2*ε*a^2)) ≤ a^3*q^2*(1/6710886400)
  outside_room : ∃ D : ℝ,
    Allows N (fun y => seen y ∧ β < q*(1+u y)) w w D ∧
    D+2*ε*a^2 ≤ a^2*q*(1/6710886400)

theorem Reserve.center_test (s : Reserve N H a q β w ε u seen) (ep : 0 ≤ ε)
    (ha : 0 < a) (hq : 0 < q) (qh : q ≤ 1/2) (le : q ≤ β)
    (v : q+β ≤ 1) (ww : w ≤ 1)
    (a0 : 1/20 ≤ α) (a1 : α ≤ 2) :
    (∑ y, 1/a * tested seen (fun i => (1+u i)*benefit α q (w-ε) (u i)) y) ≤
      α^2*((q+β)*(q+β+(w-ε)) + 1/16777216) := by
  obtain ⟨loss,all,fee⟩ := s.center_room
  have bound := sum_le_sum (s := univ) fun z _ =>
    drop_benefit (all z) s.baseSize ha (s.smaller ha le) s.edge hq qh ww
      (by linarith only [v,ww]) a0 a1 ep
  rw [show q+β+w-ε = q+β+(w-ε) by ring] at bound
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at bound
  have low := center_lower (fun y => benefit α q (w-ε) (u y))
    (fun y => le_max_right _ _) seen ha hq s.degree
  rw [← Finset.mul_sum]
  exact center_finish ha hq a0 s.farSize fee (low.trans bound)

theorem Reserve.outside_test (s : Reserve N H a q β w ε u seen) (ep : 0 ≤ ε)
    (ha : 0 < a) (hq : 0 < q) (qh : q ≤ 1/2) (le : q ≤ β)
    (ww : w ≤ 1) (a0 : 1/20 ≤ α) (a1 : α ≤ 2) :
    (∑ y, 1/a * tested seen
      (fun i => external q β (u i) (benefit α q (w-ε) (u i))) y) ≤
      α^2*(q*(w-ε)+1/16777216) := by
  obtain ⟨D,all,fee⟩ := s.outside_room
  have bound := drop_benefit all s.baseSize ha (s.smaller ha le) s.edge hq qh ww
    (by linarith only [ww]) a0 a1 ep
  rw [← Finset.mul_sum]
  apply outside_finish ha hq a0 fee
  simpa only [tested,external,ite_and] using bound

theorem Reserve.fit (s : Reserve N H a q β w ε u seen) (ep : 0 ≤ ε)
    (ha : 0 < a) (hq : 0 < q) (qh : q ≤ 1/2) (le : q ≤ β)
    (v : q+β ≤ 1) (ww : w ≤ 1) : Fits q β (w-ε) (fun _ => 1/a) u seen := by
  refine ⟨fun _ => by positivity,s.nonneg ha hq,?_,fun _ =>
    s.center_test ep ha hq qh le v ww,fun _ => s.outside_test ep ha hq qh le ww⟩
  rw [sum_const,card_univ,nsmul_eq_mul,s.sideSize]
  field_simp

end Erdos917.Profile
