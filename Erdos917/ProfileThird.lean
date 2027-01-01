import Erdos917.ProfileCommonRange
import Erdos917.ProfileCommonRecover

/-!
# A common orientation at the one-third parameter threshold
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
  {c₁ c₂ c₃ : V → V} {e : V × V} {ρ ξ ℓ γ : ℝ}

theorem third_margin (s : 0 < θ) (ord : 2*θ ≤ 1) (ratio : 3*q ≤ θ) :
    2*q ≤ (1-θ+q)*θ := by
  linarith only [mul_nonneg (sub_nonneg.mpr ratio) (show 0 ≤ 2-θ by linarith only [ord]),
    mul_nonneg s.le (show 0 ≤ 1-2*θ by linarith only [ord])]

theorem Parts.window_slack (s : Parts G A B C O q θ r) (order : 2*θ ≤ 1)
    (nonneg : 0 ≤ η)
    (rows : ∀ x ∈ A, A.card*(1+q)+2*r+η ≤
      ((hits G B x).card:ℝ)+(hits G C x).card)
    (few : 2*vacancies G B C < (A.card*(1-θ)+(A.card*q+η))*(A.card*θ)) :
    ShiftWindow G A B C q θ r (A.card*q+η) := by
  refine ⟨⟨by linarith only [s.side],by linarith only [s.other],?_,few⟩,?_⟩
  · exact mul_le_mul_of_nonneg_left (by linarith only [order]) s.pos.le
  · intro x ax
    obtain ⟨a,b,_⟩ := s.shift_bounds ax
    refine ⟨a,by linarith only [b,nonneg,Nat.cast_nonneg (α := ℝ) r],?_⟩
    unfold rowGap
    linarith only [s.side,s.other,rows x ax]

theorem Parts.window_third (s : Parts G A B C O q θ r) (order : 2*θ ≤ 1)
    (ratio : 3*q ≤ θ) (pos : 0 < η)
    (rows : ∀ x ∈ A, A.card*(1+q)+2*r+η ≤
      ((hits G B x).card:ℝ)+(hits G C x).card)
    (few : vacancies G B C ≤ A.card*(A.card*q)) :
    ShiftWindow G A B C q θ r (A.card*q+η) := by
  apply s.window_slack order pos.le rows
  have p := s.q0.trans_le s.le
  have a := mul_le_mul_of_nonneg_left (third_margin p order ratio)
    (sq_nonneg (A.card:ℝ))
  linarith only [few,a,mul_pos pos (mul_pos s.pos p)]

/-- Both the retained columns and the restored rows are available
for the same choice of the two exceptional sets. -/
theorem Parts.joint_sets (s : Parts G A B C O q θ r)
    (window : ShiftWindow G A B C q θ r Ω) :
    ∃ P Q, CommonPair G B C (A.card*q) Ω (A.card*(1-θ)) (A.card*θ) P Q ∧
      Anchors G A (B \ P) (C \ Q) r ∧ Anchors G (recovered G A B C P Q q θ r) B C r := by
  obtain ⟨P,Q,h,a⟩ := s.window_sets window
  exact ⟨P,Q,h,a,s.window_recovered window h⟩

theorem Parts.uniform_sets_third (s : Parts G A B C O q θ r) (order : 2*θ ≤ 1)
    (ratio : 3*q ≤ θ) (pos : 0 < η)
    (rows : ∀ x ∈ A, A.card*(1+q)+2*r+η ≤
      ((hits G B x).card:ℝ)+(hits G C x).card)
    (few : vacancies G B C ≤ A.card*(A.card*q)) :
    ∃ P Q, CommonPair G B C (A.card*q) (A.card*q+η) (A.card*(1-θ)) (A.card*θ) P Q ∧
      Anchors G A (B \ P) (C \ Q) r ∧ Anchors G (recovered G A B C P Q q θ r) B C r :=
  s.joint_sets (s.window_third order ratio pos rows few)

end Erdos917.Profile
