import Erdos917.GradeFull
import Erdos917.GradeNoise

/-!
# A single directional bound uniform in the choice of a subrectangle
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {a b e E U n p j m g t w J z R S : ℝ}

/-- A bound in units of ordered pairs. -/
noncomputable def allowance (a g n m : ℝ) : ℝ :=
  8*(1/g)*a^2 + 8*a*(g^3*m)+2+8*(g+1)*n*a

set_option maxHeartbeats 1400000 in
theorem real_direction (ha : 0 < a) (hb : b ≤ a)
    (he : 0 ≤ e) (hu : 0 ≤ U) (hp : 0 ≤ p) (hj : 0 ≤ j)
    (hh : 1 ≤ g) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (pmax : p ≤ w*a) (ww : w ≤ 1)
    (jmax : j ≤ J*a) (jj : J ≤ 2)
    (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (le : e ≤ E) (cost : E ≤ e+(1+4*(g+1)*n*b)) (sum : e+U = a*b)
    (raw : (g^2*a*e)^2 ≤
      (g*a*e+g*(g+1)*p*U)*(g*(g+1)*a*e+(g+1)^2*a^2*(j+2*g^3*m))) :
    (2*t-t^2)*E ≤ w*(a*b-E)+t^2*J*a^2+allowance a g n m := by
  have hg : 0 < g := by linarith only [hh]
  have raw' := price_rescale ha hg raw
  have test := real_tangent raw' (by positivity) (by positivity) t
  have z0 : 0 ≤ 1/g := by positivity
  have z1 : 1/g ≤ 1 := by rw [div_le_iff₀ hg]; simpa using hh
  have cap : e+U ≤ a^2 := by rw [sum,pow_two]; exact mul_le_mul_of_nonneg_left hb ha.le
  have ca := first_noise z0 ha hu cap pmax ww
  have cb := second_noise z0 z1 ha ((le_add_of_nonneg_right hu).trans cap) hj
    jmax jj t0 t1 (show 0 ≤ g^3*m by positivity)
  have small : 2*t-t^2+w ≤ 2 := by linarith only [ww,sq_nonneg (1-t)]
  have shift := mul_le_mul_of_nonneg_right small (sub_nonneg.mpr le)
  have inc := mul_le_mul_of_nonneg_left hb (show 0 ≤ 4*(g+1)*n by positivity)
  unfold allowance
  linarith only [test,ca,cb,shift,cost,inc,congrArg (fun x => w*x) sum]


variable {a b e E U p j m n g : ℕ} {t w J : ℝ}

theorem PriceTest.direction (test : PriceTest a b p j n m E)
    (le : E ≤ a*b) (ha : 0 < a) (hb : b ≤ a) (hg : 1 ≤ g)
    (pmax : (p:ℝ) ≤ w*a) (ww : w ≤ 1)
    (jmax : (j:ℝ) ≤ J*a) (jj : J ≤ 2)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    (2*t-t^2)*E ≤ w*((a:ℝ)*b-E)+t^2*J*(a:ℝ)^2+allowance a g n m := by
  obtain ⟨e,U,cap,spent,eq,raw⟩ := test.trimmed le hg
  unfold leftPrice rightPrice at raw
  apply real_direction (e := e) (U := U) (by exact_mod_cast ha)
    (by exact_mod_cast hb) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hg)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) pmax ww jmax jj t0 t1
    (by exact_mod_cast cap) (by exact_mod_cast spent) (by exact_mod_cast eq)
    (by exact_mod_cast raw)

end Erdos917.ColumnElim
