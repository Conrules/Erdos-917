import Erdos917.CubeEven
import Erdos917.TravelCount

/-!
# Trading higher moments for more changes of blocks
-/

namespace Erdos917.TraceFit.Travel
open Finset SimpleGraph
open scoped Classical

open Cube

variable {C I D : Type*} [Fintype C] [Fintype I] [Fintype D]
  {block : ℕ → C → I} {σ : ℕ → C → D → ℚ} {L t : ℕ}

variable {V : Type*} {G : SimpleGraph V} {X Y : Finset V} {P Q : V → V → Prop}
  {z : C → V} {k : ℕ} {w : C → V} {B : ℕ → C → I} {τ : ℕ → C → D → ℚ}


theorem Route.budget (h : Route G X P z block σ t L k)
    (hd : L < Fintype.card D) (hk : 0 < k) (hl : 0 < L) (n : ℕ) {r : ℕ}
    (size : t * Fintype.card I * ((4*n*Fintype.card D)^n * 2^Fintype.card D) ≤
      k*r*(L^2)^n) : Fits G X P r := by
  apply (h.repeated hd).fits hk
  simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]
  apply le_of_mul_le_mul_right _ (show 0 < (L^2)^n by positivity)
  rw [← mul_assoc,mul_assoc]
  exact (Nat.mul_le_mul_left _ (tail_power D n L)).trans size

theorem Route.density (h : Route G X P z block σ t L k)
    (g : Route G Y Q w B τ t L k) (hd : L < Fintype.card D) (hk : 0 < k)
    {a : ℕ} (fill : Fintype.card I * 2^Fintype.card D ≤ a*k*X.card)
    (eq : X.card = Y.card) (n : ℕ) :
    (pairs G X Y P Q).card * (L^2)^n ≤
      2*a*t*(4*n*Fintype.card D)^n*(X.card*Y.card) := by
  apply le_of_mul_le_mul_right _ hk
  calc
    _ = (pairs G X Y P Q).card * k * (L^2)^n := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (h.count g hd hk)
    _ = (X.card+Y.card)*t*Fintype.card I *
        ((tail D (band (Fintype.card D) L)).card * (L^2)^n) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (tail_power D n L)
    _ = (X.card+Y.card)*t*(4*n*Fintype.card D)^n * (Fintype.card I * 2^Fintype.card D) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ fill
    _ = _ := by rw [eq]; ring

end Erdos917.TraceFit.Travel
