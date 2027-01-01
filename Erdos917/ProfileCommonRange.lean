import Erdos917.ProfileCommonColors

/-!
# Explicit parameter ranges for simultaneous color restrictions
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d α μ : ℕ} {q θ β δ E τ η : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}
  {Ω : ℝ} {κ ν : ℕ}
  {D H X₁ Y₁ : Finset V} {i j : Fin 5} {M m l t g : ℝ}
  {T : Finset (V × V)} {K : Finset V} {ω : V × V → ℝ} {ϕ : V → ℝ}
  {Z : V → Finset V} {L₀ : V → Prop}
  {J D₁ D₂ : Finset V} {d₀ : V → ℕ}

theorem ratio_margin {e : ℝ} (tp : 0 < t) (ordered : t ≤ g) (pq : 0 < q)
    (ratio : 250*q ≤ 79*t) (pos : 0 ≤ e) (trace : 200*e ≤ q) :
    4*(g+t)*q < 2*(g+(q-e))*t-(q-e)^2 := by
  have a : 0 ≤ t-2*q := by linarith only [tp,ratio]
  have b := mul_nonneg (sub_nonneg.mpr ordered) a
  have c := mul_le_mul_of_nonneg_right ratio tp.le
  have d := mul_le_mul_of_nonneg_right ratio pq.le
  have l := mul_le_mul_of_nonneg_right trace tp.le
  have h := mul_nonneg pos (show 0 ≤ 2*q-e by linarith only [trace,pq])
  linarith only [b,c,d,l,h,mul_pos tp tp]

theorem Parts.range_closed (s : Parts G A B C O q θ r) (order : 2*θ ≤ 1)
    (few : 2*vacancies G B C ≤ (A.card*(1-θ))*(A.card*θ)) :
    SplitRange G A B C q θ r := by
  have e := sub_pos.mpr s.margin_q
  have h : 0 < 2*(A.card*θ)-(A.card*q-r) := by
    linarith only [s.margin_q,Nat.cast_nonneg (α := ℝ) r,
      mul_le_mul_of_nonneg_left s.le s.pos.le]
  apply s.split_range order
  linarith only [few,mul_pos e h]

theorem Parts.range_316 (s : Parts G A B C O q θ r) (order : 2*θ ≤ 1)
    (ratio : 250*q ≤ 79*θ) (trace : 200*(r:ℝ) ≤ A.card*q)
    (few : vacancies G B C ≤ A.card*(A.card*q)) :
    SplitRange G A B C q θ r := by
  have tp := mul_pos s.pos (s.q0.trans_le s.le)
  have o := mul_le_mul_of_nonneg_left (show θ ≤ 1-θ by linarith only [order]) s.pos.le
  have e := ratio_margin tp o (mul_pos s.pos s.q0)
    (by linarith only [mul_le_mul_of_nonneg_left ratio s.pos.le])
    (Nat.cast_nonneg (α := ℝ) r) trace
  apply s.split_range order
  linarith only [e,few]

theorem Parts.uniform_sets_316 (s : Parts G A B C O q θ r) (order : 2*θ ≤ 1)
    (ratio : 250*q ≤ 79*θ) (trace : 200*(r:ℝ) ≤ A.card*q)
    (few : vacancies G B C ≤ A.card*(A.card*q)) :
    ∃ P Q, CommonSets G A B C q θ r P Q ∧ Anchors G A (B \ P) (C \ Q) r :=
  s.uniform_sets (s.range_316 order ratio trace few)

end Erdos917.Profile
