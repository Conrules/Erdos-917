import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Two moment conditions from centered rectangles and external witnesses
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

variable {Y : Type*} [Fintype Y] {ω f u : Y → ℝ} {seen : Y → Prop}
  {q β w : ℝ} {K L Q V W z : ℕ}

/-- The slope parameter is t/q in terms of a directional bridge test. -/
noncomputable def benefit (α q w x : ℝ) : ℝ :=
  max (α*(2-α*q) - (w+q*α*(2-α*q))*x) 0

noncomputable def tested (seen : Y → Prop) (f : Y → ℝ) (y : Y) : ℝ :=
  if seen y then f y else 0

noncomputable def external (q β x : ℝ) (v : ℝ) : ℝ :=
  if β < q*(1+x) then v else 0

/-- A weighted profile on a shore of size 1+q-β. The other shore
has size q+β. Only slopes from 1/20 through 2 are needed. Both estimates allow a fixed, positive error. -/
structure Fits (q β w : ℝ) (ω u : Y → ℝ) (seen : Y → Prop) : Prop where
  nonneg : ∀ y, 0 ≤ ω y
  inputs : ∀ y, 0 ≤ u y
  size : ∑ y, ω y = 1+q-β
  center : ∀ α : ℝ, 1/20 ≤ α → α ≤ 2 →
    (∑ y, ω y * tested seen (fun i => (1+u i)*benefit α q w (u i)) y) ≤
      α^2*((q+β)*(q+β+w) + 1/16777216)
  outside : ∀ α : ℝ, 1/20 ≤ α → α ≤ 2 →
    (∑ y, ω y * tested seen
      (fun i => external q β (u i) (benefit α q w (u i))) y) ≤
      α^2*(q*w+1/16777216)

/-- Increasing either parameter makes every benefit no larger. -/
theorem benefit_le {x α Q W : ℝ} (x0 : 0 ≤ x) (qq : q ≤ Q)
    (qh : Q ≤ 1/2) (ww : w ≤ W) (p : 0 ≤ α) (pa : α ≤ 2) :
    benefit α Q W x ≤ benefit α q w x := by
  have c : 0 ≤ 2-α*(Q+q) := by
    have z : Q+q ≤ 1 := by linarith only [qq,qh]
    linarith only [mul_le_mul_of_nonneg_left z p,pa]
  have d := mul_nonneg (sub_nonneg.mpr qq) (mul_nonneg p c)
  have a := mul_nonneg (sub_nonneg.mpr qq) (sq_nonneg α)
  have le : w+q*α*(2-α*q) ≤ W+Q*α*(2-α*Q) := by linarith only [ww,d]
  exact max_le_max (by linarith only [a,mul_le_mul_of_nonneg_right le x0]) le_rfl

end Erdos917.Profile
