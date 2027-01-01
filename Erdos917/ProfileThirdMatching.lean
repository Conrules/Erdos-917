import Erdos917.ProfileThirdUniform

/-!
# Matching thresholds for two simultaneous charge estimates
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
  {c₁ c₂ c₃ : V → V} {e : ℕ} {ε : ℝ} {ρ ξ ℓ γ : ℝ}
  {j₀ : ℕ} {S₁ S₂ D₀ : Finset V} {w₀ : V}
  {i₀ h₀ : ℕ} {t₁ : ℝ}

theorem Space.third_charge (sp : Space (δ/3) (ε/2) η k h) [Fintype V]
    (crit : EdgeCritical G 5) (low : MatchingBound G μ)
    (large : 1024 ≤ η^4*Fintype.card V)
    (small : 30*(μ:ℝ) ≤ (η^4/1024)^4 * Fintype.card V) :
    ∃ R : Finset V, ThirdCharges G R δ ε ∧ FullCharges G R (δ/3) (ε/2) := by
  obtain ⟨R,d,u⟩ := wide_cores crit low sp.pos sp.le large small sp.tests
  have l := pow_le_pow_of_le_one sp.pos.le sp.le (show 1 ≤ 4 by decide)
  rw [pow_one] at l
  have one : 1 ≤ η*Fintype.card V := by
    linarith only [large,mul_le_mul_of_nonneg_right l
      (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]
  exact ⟨R,sp.third one u,sp.full one u⟩

/-- For fixed positive margins δ and ε the matching ratio and the
minimum order are uniform in the graph, admissible core and both estimates. -/
theorem matching_third (dp : 0 < δ) (ep : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} {μ : ℕ},
      EdgeCritical G 5 → MatchingBound G μ → N ≤ Fintype.card V →
      (μ:ℝ) ≤ c*Fintype.card V → ∃ R : Finset V, ThirdCharges G R δ ε ∧ FullCharges G R (δ/3) (ε/2) := by
  obtain ⟨η,k,h,sp⟩ := choose_space (show 0 < δ/3 by positivity)
    (show 0 < ε/2 by positivity)
  have p := sp.pos
  obtain ⟨N,large⟩ := exists_nat_gt (1024/η^4)
  refine ⟨(η^4/1024)^4/30,by positivity,N,?_⟩
  intro V _ G μ crit low many small
  apply sp.third_charge crit low
  · have le : (N:ℝ) ≤ Fintype.card V := Nat.cast_le.mpr many
    rw [mul_comm]
    exact ((div_lt_iff₀ (by positivity)).mp (large.trans_le le)).le
  · linarith only [small]

end Erdos917.Profile
