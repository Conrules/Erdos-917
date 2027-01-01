import Erdos917.ProfileRelay

/-!
# A common bound for all three-edge tests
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

theorem Ballots.relay_entry (h : Ballots G A W R r F T ω δ)
    (d : Relays G B U R c₁ c₂ c₃) (m : v ∈ U)
    (col : ∀ e ∈ T, ∀ w ∈ B, F e.1 e.2 w ≠ 1) :
    frequency G F T ω v ≤
      ((A.card:ℝ)-(hits G A (c₁ v)).card) +
      ((A.card:ℝ)-(hits G A (c₂ v)).card) +
      ((A.card:ℝ)-(hits G A (c₃ v)).card) + 3*δ := by
  let bad (u : V) := fun e : V × V => ¬ checkedAt G F u e
  have a : frequency G F T ω v ≤
      votes T ω (bad (c₁ v)) + votes T ω (fun e => bad (c₂ v) e ∨ bad (c₃ v) e) := by
    apply votes_cover h.pos
    intro e em rev
    by_contra! notbad
    exact d.exclude m (h.color e em) (col e em)
      (not_not.mp notbad.1) (not_not.mp notbad.2.1) (not_not.mp notbad.2.2) rev
  have t := votes_cover (P := fun e => bad (c₂ v) e ∨ bad (c₃ v) e)
    (Q := bad (c₂ v)) (R := bad (c₃ v)) h.pos (fun _ _ h => h)
  unfold bad at a t
  unfold checkedAt at a t
  linarith only [a,t,h.failure (d.first v m),h.failure (d.next v m),h.failure (d.last v m)]

theorem Ballots.relay_sum (h : Ballots G A W R r F T ω δ)
    (d : Relays G B U R c₁ c₂ c₃)
    (col : ∀ e ∈ T, ∀ w ∈ B, F e.1 e.2 w ≠ 1)
    (one : ∀ v ∈ U, (A.card:ℝ) ≤ (hits G A (c₁ v)).card + t)
    (two : ∀ v ∈ U, (A.card:ℝ) ≤ (hits G A (c₂ v)).card + ℓ)
    (three : ∀ v ∈ U, (A.card:ℝ) ≤ (hits G A (c₃ v)).card + γ) :
    ∑ e ∈ T, ((reversedSet G F U e).card:ℝ)*ω e ≤ U.card*(t+ℓ+γ+3*δ) := by
  rw [← frequency_sum]
  have b : ∀ v ∈ U, frequency G F T ω v ≤ t+ℓ+γ+3*δ := by
    intro v m
    linarith only [h.relay_entry d m col,one v m,two v m,three v m]
  simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum b)

end Erdos917.Profile
