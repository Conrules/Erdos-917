import Erdos917.CubeSphere

/-!
# A sphere cover on each side of a rectangular bridge problem
-/

namespace Erdos917.TraceFit.Cube
open Finset
open scoped Classical

variable {D : Type*} [Fintype D] {k : ℕ} {f : ℕ → ℚ}

open SimpleGraph

variable {V I C J : Type*} [Fintype I] [Fintype C] [Fintype J] {G : SimpleGraph V}
    {X Y : Finset V} {P Q : V → V → Prop} {L : ℕ}
    {z : C → V} {block : C → I} {σ : C → D → ℚ}
    {w : J → V} {group : J → I} {τ : J → D → ℚ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : V → E} {g : I → D → E} {u : C → E} {r : C → ℝ}
    {e' : V → F} {g' : I → D → F} {v : J → F} {t : J → ℝ}
    {B ε δ B' ε' δ' : ℝ}

theorem SphereCover.count (h : SphereCover X e z block σ g u r k L B ε δ)
    (h' : SphereCover Y e' w group τ g' v t k L B' ε' δ')
    (base : Opposite G X P e δ) (base' : Opposite G Y Q e' δ')
    (hd : L < Fintype.card D) (hk : 0 < k) :
    (pairs G X Y P Q).card * k * L^2 ≤
      (X.card+Y.card) * Fintype.card I * (Fintype.card D * 2^Fintype.card D) :=
  (h.samples base).count (h'.samples base') hd hk

theorem SphereCover.density (h : SphereCover X e z block σ g u r k L B ε δ)
    (h' : SphereCover Y e' w group τ g' v t k L B' ε' δ')
    (base : Opposite G X P e δ) (base' : Opposite G Y Q e' δ')
    (hd : L < Fintype.card D) (hk : 0 < k)
    {a : ℕ} (fill : Fintype.card I * 2^Fintype.card D ≤ a*k*X.card)
    (eq : X.card = Y.card) :
    (pairs G X Y P Q).card * L^2 ≤ 2*a*Fintype.card D*(X.card*Y.card) := by
  have b := h.count h' base base' hd hk
  apply le_of_mul_le_mul_right _ hk
  calc
    _ = (pairs G X Y P Q).card * k * L^2 := by ring
    _ ≤ _ := b
    _ = (X.card+Y.card)*Fintype.card D*(Fintype.card I * 2^Fintype.card D) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ fill
    _ = _ := by rw [eq]; ring

end Erdos917.TraceFit.Cube
