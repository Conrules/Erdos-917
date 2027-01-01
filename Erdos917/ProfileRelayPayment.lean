import Erdos917.ProfileRelayBlock
import Erdos917.ProfileRelayMass

/-!
# A continuous price at the second family of deletion targets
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

theorem continuous_cutoff (pq : 0 < q) (pk : 0 ≤ ρ) (kq : ρ ≤ q)
    (pm : 0 ≤ m) (pc : 0 ≤ γ) (pay : γ < ρ → q ≤ γ+m) :
    ρ/q*max 0 (q-m) ≤ γ := by
  rcases le_total q m with over|under
  · rwa [max_eq_left (sub_nonpos.mpr over),mul_zero]
  rw [max_eq_right (sub_nonneg.mpr under)]
  have h := mul_le_mul_of_nonneg_right ((div_le_one pq).mpr kq) (sub_nonneg.mpr under)
  rcases lt_or_ge γ ρ with low|high
  · linarith only [h,pay low]
  apply le_trans _ high
  rw [div_mul_eq_mul_div,div_le_iff₀ pq]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ pm) pk

noncomputable def relayBill (G : SimpleGraph V) (F : V → V → V → Fin 5)
    (C U : Finset V) (r : ℕ) (q ρ : ℝ) (e : V × V) :=
  ρ/q * max 0 (q - ((C.card:ℝ)-(hits G C e.1).card+r+(reversedSet G F U e).card))

theorem relay_payment (c : Dye G e.1 e.2 r (F e.1 e.2))
    (hp : F e.1 e.2 p = 1)
    (ord : ∀ v ∈ C \ Q, F e.1 e.2 v ≠ 2)
    (pq : 0 < q) (pk : 0 ≤ ρ) (kq : ρ ≤ q)
    (pc : 0 ≤ γ) (cheap : γ < ρ → hits G Q p ⊆ U ∧ q ≤ γ+(hits G C p).card) :
    relayBill G F C U r q ρ e ≤ γ := by
  apply continuous_cutoff pq pk kq _ pc
  · intro low
    obtain ⟨sub,pay⟩ := cheap low
    exact pay.trans (add_le_add le_rfl (relay_cover c hp ord sub))
  exact add_nonneg (add_nonneg (sub_nonneg.mpr (hits_le _ _ _))
    (Nat.cast_nonneg r)) (Nat.cast_nonneg _)

theorem Parts.positive_relay (s : Parts G A B C O q θ r)
    (c : Dye G e.1 e.2 r (F e.1 e.2)) (hp : F e.1 e.2 p = 1)
    (ord : ∀ v ∈ C \ Q, F e.1 e.2 v ≠ 2)
    (included : p ∈ B → hits G Q p ⊆ U)
    (positive : 0 < relayBill G F C U r (A.card*q) ρ e) : p ∉ B := by
  apply s.relay_external c hp ord included
  by_contra! h
  have z : A.card*q-((C.card:ℝ)-(hits G C e.1).card+r+
      (reversedSet G F U e).card) ≤ 0 := by
    linarith only [h,Nat.cast_nonneg (α := ℝ) r]
  rw [relayBill,max_eq_left z,mul_zero] at positive
  exact lt_irrefl _ positive

end Erdos917.Profile
