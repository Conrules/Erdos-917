import Erdos917.ProfilePopular

/-!
# A rate for simultaneous payments using a triangle bound
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

/-- The four size parameters are actual counts. The first threshold is t.
The second and third thresholds can be as large as b. -/
structure Rate (a b h t Ω : ℝ) : Prop where
  low : 1 ≤ Ω
  high : Ω ≤ 2
  enough : 2*b ≤ a-t ∨ 2*(t+b) ≤ Ω*(a+h-b)

variable {a b h t Ω u v w D e : ℝ}

theorem Rate.base (s : Rate a b h t Ω) (nn : 0 ≤ D) (e : ℝ) :
    D+e ≤ Ω*D+e :=
  add_le_add_left (le_mul_of_one_le_left nn s.low) e

theorem Rate.mixed (s : Rate a b h t Ω)
    (nu : 0 ≤ u) (nv : 0 ≤ v) (nn : 0 ≤ D) (ne : 0 ≤ e)
    (bound : a+b-u-v-w ≤ D)
    (large : a-t < w → v+w ≤ 2*b ∧ u+w ≤ a+b-h+e) :
    t+b-u-v ≤ Ω*D+e := by
  rcases le_or_gt w (a-t) with small|big
  · exact le_trans (by linarith only [bound,small,ne]) (s.base nn e)
  obtain ⟨total,pair⟩ := large big
  rcases s.enough with le|le
  · linarith only [nv,total,big,le]
  have m : a+h-b-u-v ≤ 2*D+e := by
    linarith only [total,pair,bound,ne]
  have op : 0 ≤ Ω := by linarith only [s.low]
  linarith only [le,mul_le_mul_of_nonneg_left m op,
    mul_le_mul_of_nonneg_right s.high (add_nonneg (add_nonneg nu nv) ne)]

theorem unit_rate (s : 2*b ≤ a-t ∨ 2*(t+b) ≤ a+h-b) :
    Rate a b h t 1 :=
  ⟨le_rfl,by norm_num,by simpa only [one_mul] using s⟩

theorem double_rate (s : t+b ≤ a+h-b) :
    Rate a b h t 2 :=
  ⟨by norm_num,le_rfl,.inr (by linarith only [s])⟩

end Erdos917.Profile
