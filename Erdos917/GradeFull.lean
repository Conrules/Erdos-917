import Erdos917.GradeRatio

/-!
# A count that also covers short rectangles and an arbitrary real direction
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {a b e E U p j m n g : ℕ}

theorem PriceTest.trimmed (test : PriceTest a b p j n m E)
    (le : E ≤ a*b) (hg : 1 ≤ g) :
    ∃ e U, e ≤ E ∧ E ≤ e+(1+4*(g+1)*n*b) ∧ e+U = a*b ∧
      (g^2*a*e)^2 ≤ leftPrice g a e p U * rightPrice g a e j m := by
  let e := E-(1+4*(g+1)*n*b)
  have cap : e ≤ E := Nat.sub_le _ _
  refine ⟨e,a*b-e,cap,by unfold e; omega,by omega,?_⟩
  by_cases z : e=0
  · simp [z]
  have eq : e+(a*b-E+1)+4*(g+1)*n*b = a*b := by unfold e at *; omega
  have s := test g hg (a*b-E+1) e (Nat.succ_pos _) (by omega) eq.le
  unfold leftPrice at *
  exact s.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _))

variable {a b e E U p j m g t w J z R S : ℝ}

theorem real_tangent (rs : e^2 ≤ R*S) (hr : 0 ≤ R) (hs : 0 ≤ S) (t : ℝ) :
    2*t*e ≤ R+t^2*S := by
  rcases eq_or_lt_of_le hs with zero|pos
  · rw [← zero,mul_zero] at rs
    have h : e = 0 := by nlinarith only [rs]
    simpa [h,← zero] using hr
  apply le_of_mul_le_mul_left _ pos
  linarith only [rs,sq_nonneg (t*S-e)]

set_option maxHeartbeats 1200000 in
theorem price_rescale (ha : 0 < a) (hg : 0 < g)
    (raw : (g^2*a*e)^2 ≤
      (g*a*e+g*(g+1)*p*U)*(g*(g+1)*a*e+(g+1)^2*a^2*(j+2*g^3*m))) :
    e^2 ≤ ((1/g)*e+(1+1/g)*(p/a)*U)*
      ((1+1/g)*e+(1+1/g)^2*a*(j+2*g^3*m)) := by
  let L := g^2*a
  have pos : 0 < L := by unfold L; positivity
  have c : L*((1/g)*e+(1+1/g)*(p/a)*U) = g*a*e+g*(g+1)*p*U := by
    unfold L
    field_simp
  have d : L*((1+1/g)*e+(1+1/g)^2*a*(j+2*g^3*m)) =
      g*(g+1)*a*e+(g+1)^2*a^2*(j+2*g^3*m) := by
    unfold L
    field_simp
  rw [← c,← d,mul_pow,mul_mul_mul_comm L _ L,← sq] at raw
  exact (mul_le_mul_iff_right₀ (pow_pos pos 2)).mp raw


end Erdos917.ColumnElim
