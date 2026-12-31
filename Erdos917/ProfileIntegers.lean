import Erdos917.ProfileKnots

/-!
# Integer units for a certificate on an interval of core parameters
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

def base : ℕ := 65536
def unitCost : ℕ := 400 * base^2
def scale : ℕ := 10000000 * unitCost

noncomputable def toMass (n : ℕ) := (n:ℝ)/base

theorem base_pos : 0 < (base:ℝ) := by norm_num [base]

theorem toMass_nonneg (n : ℕ) : 0 ≤ toMass n := div_nonneg (Nat.cast_nonneg _) base_pos.le

theorem scale_pos : 1 ≤ scale := by decide

/-- All bounds on the sizes are in units of 1/65536. The threshold
test is d < k*x, where x is the normalized missing degree. -/
structure Frame where
  Q : ℕ
  W : ℕ
  V : ℕ
  k : ℕ
  d : ℕ
  s : ℕ

/-- A slope z/20, its weight in the center test, and its weight in
the test that uses only external witnesses. -/
structure Mix where
  z : ℕ
  c : ℕ
  e : ℕ

def Mix.ray (f : Frame) (m : Mix) : Ray :=
  let a := m.z * (40 * base - m.z * f.Q)
  ⟨a * base, a * f.Q + 400 * base * f.W, m.c, m.e⟩

def Mix.cost (f : Frame) (m : Mix) : ℕ :=
  m.z^2*(m.c*(f.V*(f.V+f.W)+256) + m.e*(f.Q*f.W+256))

def Frame.bill (f : Frame) (P : List Mix) : ℕ :=
  (P.map (Mix.cost f)).sum

def Frame.ok (f : Frame) (D : ℕ) (P : List Mix) : Bool :=
  (P.all fun m => decide (m.z ≤ 40)) &&
  verify scale D f.d f.k (P.map (Mix.ray f))

variable {Y : Type*} [Fintype Y] {ω u : Y → ℝ} {seen : Y → Prop}
  {q β w : ℝ} {f : Frame} {m : Mix}

/-- An interval estimate used to bound all the tests in a frame. -/
structure Inside (f : Frame) (q β w : ℝ) : Prop where
  q0 : 0 ≤ q
  β0 : 0 ≤ β
  w0 : 0 ≤ w
  qmax : q ≤ toMass f.Q
  half : f.Q ≤ base/2
  wmax : w ≤ toMass f.W
  vmax : q+β ≤ toMass f.V
  smin : toMass f.s ≤ 1+q-β
  qmin : toMass f.k ≤ q
  bmax : β ≤ toMass (f.d+f.k)

theorem Inside.switch (h : Inside f q β w) {x : ℝ} (hx : 0 ≤ x)
    (yes : (f.d:ℝ) < f.k*x) : β < q*(1+x) := by
  have r := mul_le_mul_of_nonneg_right h.qmin (show 0 ≤ 1+x by positivity)
  have up := h.bmax
  apply lt_of_le_of_lt up
  apply lt_of_lt_of_le _ r
  unfold toMass
  rw [div_mul_eq_mul_div]
  apply (div_lt_div_iff_of_pos_right base_pos).mpr
  push_cast
  linarith only [yes]

end Erdos917.Profile
