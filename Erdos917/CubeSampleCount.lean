import Erdos917.CubeSamples

/-!
# An incidence-dependent family of Hamming samples bounds all certified edges
-/

namespace Erdos917.TraceFit.Cube
open Finset
open scoped Classical

variable {D : Type*} [Fintype D] {k : ℕ} {f : ℕ → ℚ}

open SimpleGraph

variable {V I C : Type*} [Fintype I] [Fintype C] {G : SimpleGraph V}
    {X Y : Finset V} {P Q : V → V → Prop} {L R : ℕ}
    {z : C → V} {block : C → I} {σ : C → D → ℚ} {p x : V} {c : C}

theorem Samples.fits (h : Samples G X P z block σ k L)
    (hd : L < Fintype.card D) (hk : 0 < k) {t : ℕ}
    (capacity : Fintype.card I * (tail D (band (Fintype.card D) L)).card ≤ k*t) :
    Fits G X P t := by
  apply (h.repeated hd).fits hk
  simpa only [Fintype.card_prod,Fintype.card_coe] using capacity

theorem Samples.budget (h : Samples G X P z block σ k L)
    (hd : L < Fintype.card D) (hk : 0 < k) (hl : 0 < L) {t : ℕ}
    (capacity : Fintype.card I * (Fintype.card D * 2^Fintype.card D) ≤ k*t*L^2) :
    Fits G X P t := by
  apply h.fits hd hk
  apply le_of_mul_le_mul_right _ (show 0 < L^2 by positivity)
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left _ (dimension D L)).trans capacity

variable {B : Type*} [Fintype B] {w : B → V} {group : B → I} {τ : B → D → ℚ}

theorem Samples.count (h : Samples G X P z block σ k L)
    (g : Samples G Y Q w group τ k L) (hd : L < Fintype.card D) (hk : 0 < k) :
    (pairs G X Y P Q).card * k * L^2 ≤
      (X.card+Y.card) * Fintype.card I * (Fintype.card D * 2^Fintype.card D) := by
  have r := (h.repeated hd).same (g.repeated hd) hk rfl
  simp only [Fintype.card_prod,Fintype.card_coe] at r
  calc
    _ ≤ _ := Nat.mul_le_mul_right _ r
    _ = (X.card+Y.card) * Fintype.card I *
        ((tail D (band (Fintype.card D) L)).card * L^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (dimension D L)

end Erdos917.TraceFit.Cube
