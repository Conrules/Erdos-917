import Erdos917.ShiftedGreedy

/-!
# Real data needed for the three-shore inequality

The internal-edge estimate is used at rational test points p/q.
The implication in the payment rule follows by clearing positive
factors, including when the right side of the demand is negative.
-/

namespace Erdos917
namespace Accounts

theorem payment {c h D J H p q : ℝ}
    (hc : 0 < c) (hd : 0 ≤ D) (lower : H ≤ D+J)
    (pay : 0 < h → 2*h*J ≤ (6*c+h)*D)
    (pos : 0 < p) (small : 3*p < 2*q)
    (test : 0 ≤ 2*q*h-p*(6*c+3*h)) : 0 ≤ q*D-p*H := by
  have ph : 0 < h := by
    by_contra! neg
    linarith only [test,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr small.le) neg,
      mul_pos pos hc]
  have upper : 2*h*H ≤ (6*c+3*h)*D := by
    linarith only [pay ph,mul_le_mul_of_nonneg_left lower ph.le]
  apply le_of_mul_le_mul_left _ ph
  linarith only [mul_le_mul_of_nonneg_left upper pos.le,mul_nonneg test hd]

structure Side where
  c : ℝ
  y : ℝ
  o : ℝ
  m : ℝ
  b : ℝ
  q : ℝ
  D : ℝ

noncomputable def Side.demand (s : Side) (u next prev : ℝ) :=
  next+prev+u*s.q+(s.y-s.q)*(s.y-s.q-s.m)-s.y*(s.c-s.y)

noncomputable def Side.margin (s : Side) (n S : ℝ) := 5*n-3*S-s.o-3*s.c

structure Good (s : Side) (n S u z next prev : ℝ) : Prop where
  count : s.y = s.c - (S+u-n) + s.o
  over : z ≤ s.o
  positive : 0 < s.c
  nonneg : 0 ≤ s.m
  cover : s.m ≤ s.b
  rank : s.b ≤ s.q
  fit : s.q+s.m ≤ s.y
  lower : 2*s.y ≤ s.m+s.b+s.c
  extra : 0 ≤ s.D
  rule : ∀ p q : ℝ, 0 < p → 3*p < 2*q →
    0 ≤ 2*q*(s.margin n S)-p*(6*s.c+3*(s.margin n S)) →
      0 ≤ q*s.D-p*(s.demand u next prev)

structure Cross (s t : Side) (n H : ℝ) : Prop where
  non : 0 ≤ H
  cap : H ≤ n*n
  forward : s.b*t.b+s.m*(t.q-t.b) ≤ H
  reverse : s.b*t.b+t.m*(s.q-s.b) ≤ H

structure Data where
  n : ℝ
  u : ℝ
  z : ℝ
  a : Side
  b : Side
  d : Side
  ab : ℝ
  bd : ℝ
  da : ℝ
  C : ℝ

noncomputable def Data.sum (t : Data) := t.a.c+t.b.c+t.d.c

noncomputable def Data.base (t : Data) :=
  t.a.c*t.a.c + t.b.c*t.b.c + (t.n-t.a.c-t.b.c)*t.d.c + (t.d.c-t.b.c)*t.d.o

noncomputable def Data.left (t : Data) :=
  t.C - t.base - (t.a.D+t.b.D+t.d.D)

structure Sound (t : Data) : Prop where
  u0 : 0 ≤ t.u
  un : t.u ≤ t.n
  z0 : 0 ≤ t.z
  ab : t.a.c ≤ t.b.c
  bd : t.b.c ≤ t.d.c
  dn : t.d.c ≤ t.n
  room : t.a.c+t.b.c ≤ t.n
  overlap : t.a.o+t.b.o+t.d.o+t.n = t.sum+t.u+t.z
  a : Good t.a t.n t.sum t.u t.z t.ab t.da
  b : Good t.b t.n t.sum t.u t.z t.bd t.ab
  d : Good t.d t.n t.sum t.u t.z t.da t.bd
  abPair : Cross t.a t.b t.n t.ab
  bdPair : Cross t.b t.d t.n t.bd
  daPair : Cross t.d t.a t.n t.da
  upper : t.C ≤ t.n*t.n
  baseline : 0 ≤ t.left
  common : 0 ≤ 3*t.left-t.u*(5*t.n-3*t.sum-t.z-3*t.d.c)

theorem Sound.nonnegative {t : Data} (h : Sound t) : 0 ≤ t.base := by
  unfold Data.base
  exact add_nonneg (add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    (mul_nonneg (by linarith only [h.room]) h.d.positive.le))
    (mul_nonneg (sub_nonneg.mpr h.bd) (h.z0.trans h.d.over))

theorem Sound.extra_bound {t : Data} (h : Sound t) : t.a.D + t.b.D + t.d.D ≤ t.C := by
  have a := h.baseline
  unfold Data.left at a
  linarith only [a,h.nonnegative]

end Accounts
end Erdos917
