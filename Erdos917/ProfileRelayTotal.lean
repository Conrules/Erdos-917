import Erdos917.ProfileRelayPayment
import Erdos917.ProfileVoteRows

/-!
# A weighted lower bound without discarding columns at a fixed cutoff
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

theorem relay_floor (G : SimpleGraph V) (F : V → V → V → Fin 5)
    (C U : Finset V) (r : ℕ) (e : V × V) (pq : 0 < q) (pk : 0 < ρ) :
    q-r ≤ q/ρ*relayBill G F C U r q ρ e +
      ((C.card:ℝ)-(hits G C e.1).card)+(reversedSet G F U e).card := by
  have h : q/ρ*(ρ/q) = 1 := by field_simp
  rw [relayBill,← mul_assoc,h,one_mul]
  linarith only [le_max_right (0:ℝ) (q-((C.card:ℝ)-(hits G C e.1).card+r+
    (reversedSet G F U e).card))]

theorem Ballots.relay_total (h : Ballots G A W R r F T ω δ)
    (d : Relays G B U R c₁ c₂ c₃)
    (col : ∀ e ∈ T, ∀ w ∈ B, F e.1 e.2 w ≠ 1)
    (one : ∀ v ∈ U, (A.card:ℝ) ≤ (hits G A (c₁ v)).card + t)
    (two : ∀ v ∈ U, (A.card:ℝ) ≤ (hits G A (c₂ v)).card + ℓ)
    (three : ∀ v ∈ U, (A.card:ℝ) ≤ (hits G A (c₃ v)).card + γ)
    (C : Finset V) (pq : 0 < q) (pk : 0 < ρ) :
    (q-r)*(∑ a ∈ T, ω a) ≤
      q/ρ*(∑ a ∈ T, relayBill G F C U r q ρ a * ω a) +
      vacancies G A C + U.card*(t+ℓ+γ+3*δ) := by
  have z := sum_le_sum (s := T) (fun a am =>
    mul_le_mul_of_nonneg_right (relay_floor G F C U r a pq pk) (h.pos a am))
  simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum] at z
  exact z.trans (add_le_add (add_le_add le_rfl (h.row_cost C))
    (h.relay_sum d col one two three))

end Erdos917.Profile
