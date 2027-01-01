import Erdos917.ProfileCommonPair

/-!
# The two color totals use the actual missing degree of each row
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

abbrev SplitRange (G : SimpleGraph V) (A B C : Finset V) (q θ : ℝ) (r : ℕ) :=
  CutRange G B C (A.card*q) (A.card*q-r) (A.card*(1-θ)) (A.card*θ)

theorem Parts.split_range (s : Parts G A B C O q θ r) (order : 2*θ ≤ 1)
    (few : 4*vacancies G B C <
      2*(A.card*(1-θ)+(A.card*q-r))*(A.card*θ)-(A.card*q-r)^2) :
    SplitRange G A B C q θ r := by
  refine ⟨by linarith only [s.side],by linarith only [s.other],?_,by linarith only [few,sq_nonneg (A.card*q-r)]⟩
  apply mul_le_mul_of_nonneg_left _ s.pos.le
  linarith only [order]

theorem Parts.shift_bounds (s : Parts G A B C O q θ r) (ax : x ∈ A) :
    0 ≤ rowGap G A B x q-r ∧ rowGap G A B x q-r ≤ A.card*q-r ∧
    A.card*q-r-(rowGap G A B x q-r) ≤ rowGap G A C x q-r := by
  have e := s.rowGap_sum ax
  unfold rowGap at *
  refine ⟨by linarith only [s.deg_A ax],by linarith only [hits_le G B x],
    by linarith only [e]⟩

theorem group_row_bound (G : SimpleGraph V) (A B : Finset V) (q : ℝ)
    (pair : Tints G x f r {i,j}) :
    B.card-A.card*q+(rowGap G A B x q-r) ≤
      ((group B f i).card:ℝ)+(group B f j).card := by
  have a := pair.shade_sum B
  rw [shade_group,shade_group,near_hits] at a
  unfold rowGap
  linarith only [a]

theorem shifted_minority {u v b c : ℝ}
    (u0 : 0 ≤ u) (v0 : 0 ≤ v) (order : 2*u ≤ b)
    (gt : 0 < g) (tt : 0 < t) (bt : g ≤ b) (ct : t ≤ c) (few : 2*M < g*t)
    (cost : (b-u)*v+u*(c-v) ≤ M) :
    2*u < g ∧ 2*v < t := by
  obtain ⟨_,a,d⟩ := minority_mass u0 v0 order tt.le bt ct few cost
  constructor
  · apply lt_of_mul_lt_mul_right _ tt.le
    linarith only [few,d]
  · apply lt_of_mul_lt_mul_right _ gt.le
    linarith only [few,a]

/-- A common lower bound for the excess in the two row totals.
The bound can exceed the default value when all rows have extra slack. -/
structure ShiftWindow (G : SimpleGraph V) (A B C : Finset V) (q θ : ℝ) (r : ℕ) (Ω : ℝ) : Prop where
  cut : CutRange G B C (A.card*q) Ω (A.card*(1-θ)) (A.card*θ)
  row : ∀ x ∈ A, 0 ≤ rowGap G A B x q-r ∧ rowGap G A B x q-r ≤ Ω ∧
    Ω-(rowGap G A B x q-r) ≤ rowGap G A C x q-r

theorem Parts.standard_window (s : Parts G A B C O q θ r)
    (range : SplitRange G A B C q θ r) :
    ShiftWindow G A B C q θ r (A.card*q-r) :=
  ⟨range,fun _ ax => s.shift_bounds ax⟩

theorem Parts.window_classes (s : Parts G A B C O q θ r) (ax : x ∈ A)
    (range : ShiftWindow G A B C q θ r Ω) (c : Dye G x y r f)
    (pair : Tints G x f r {i,j}) (di : i ≠ 4) (dj : j ≠ 4) (ij : i ≠ j)
    (order : (group B f j).card ≤ (group B f i).card)
    (de : δ = rowGap G A B x q-r) :
    2*((group B f j).card:ℝ) < B.card-A.card*q+δ ∧
    2*((group C f i).card:ℝ) < C.card-A.card*q+Ω-δ := by
  obtain ⟨lo,hi,sub⟩ := range.row x ax
  rw [← de] at lo hi sub
  have left := group_row_bound G A B q pair
  have right := group_row_bound G A C q pair
  rw [← de] at left
  have d := (s.open_view ax c).shade_bill (B := B) (C := C) di dj ij
  simp only [shade_group] at d
  have e : ((group B f j).card:ℝ) ≤ (group B f i).card := Nat.cast_le.mpr order
  have l : 0 < (B.card:ℝ)-A.card*q+δ := by linarith only [s.gap_pos,range.cut.side,lo]
  have h : 0 < (C.card:ℝ)-A.card*q+Ω-δ := by
    linarith only [range.cut.other,hi,mul_pos s.pos (s.q0.trans_le s.le)]
  exact shifted_minority (Nat.cast_nonneg (group B f j).card) (Nat.cast_nonneg (group C f i).card)
    (by linarith only [e] : 2*((group B f j).card:ℝ) ≤
      (group B f i).card+((group B f j).card:ℝ))
    l h left
    (by linarith only [right,sub] : (C.card:ℝ)-A.card*q+Ω-δ ≤
      ((group C f i).card:ℝ)+(group C f j).card)
    (by rw [range.cut.side,range.cut.other,add_sub_cancel_left,add_sub_cancel_left]; exact range.cut.gap lo hi)
    (by linarith only [d])

theorem Parts.shifted_classes (s : Parts G A B C O q θ r) (ax : x ∈ A)
    (range : SplitRange G A B C q θ r) (c : Dye G x y r f)
    (pair : Tints G x f r {i,j}) (di : i ≠ 4) (dj : j ≠ 4) (ij : i ≠ j)
    (order : (group B f j).card ≤ (group B f i).card)
    (de : δ = rowGap G A B x q-r) :
    2*((group B f j).card:ℝ) < B.card-A.card*q+δ ∧
    2*((group C f i).card:ℝ) < C.card-A.card*q+(A.card*q-r)-δ :=
  s.window_classes ax (s.standard_window range) c pair di dj ij order de

end Erdos917.Profile
