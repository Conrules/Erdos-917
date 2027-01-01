import Erdos917.ProfileUniformCharge

/-!
# An induced matching hypothesis for simultaneous prices on every core
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L T : Finset V} {u v x y z p b : V}
  {r k d i j ℓ t h n : ℕ} {q β : ℝ} {w : ℕ → V} {f : V → Fin 5}
  {α κ ν : ℕ} {Ω : ℝ}
  {δ η ε : ℝ} {μ e : ℕ}

theorem Space.charge (sp : Space δ ε η k h) [Fintype V]
    (crit : EdgeCritical G 5) (low : MatchingBound G μ)
    (large : 1024 ≤ η^4*Fintype.card V)
    (small : 30*(μ:ℝ) ≤ (η^4/1024)^4 * Fintype.card V) :
    ∃ R : Finset V, FullCharges G R δ ε := by
  obtain ⟨R,d,u⟩ := wide_cores crit low sp.pos sp.le large small sp.tests
  have l := pow_le_pow_of_le_one sp.pos.le sp.le (show 1 ≤ 4 by decide)
  rw [pow_one] at l
  have one : 1 ≤ η*Fintype.card V := by
    linarith only [large,mul_le_mul_of_nonneg_right l
      (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]
  exact ⟨R,sp.full one u⟩

/-- For fixed positive margins δ and ε the matching ratio and the
minimum order are uniform in the graph, core and all three lists. -/
theorem matching_charge (dp : 0 < δ) (ep : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} {μ : ℕ},
      EdgeCritical G 5 → MatchingBound G μ → N ≤ Fintype.card V →
      (μ:ℝ) ≤ c*Fintype.card V → ∃ R : Finset V, FullCharges G R δ ε := by
  obtain ⟨η,k,h,sp⟩ := choose_space dp ep
  have p := sp.pos
  obtain ⟨N,large⟩ := exists_nat_gt (1024/η^4)
  refine ⟨(η^4/1024)^4/30,by positivity,N,?_⟩
  intro V _ G μ crit low many small
  apply sp.charge crit low
  · have le : (N:ℝ) ≤ Fintype.card V := Nat.cast_le.mpr many
    rw [mul_comm]
    exact ((div_lt_iff₀ (by positivity)).mp (large.trans_le le)).le
  · linarith only [small]

end Erdos917.Profile
