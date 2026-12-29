import Erdos917.TravelTranslate

/-!
# Combining the projection and displacement bounds on a finite grid
-/

namespace Erdos917.TraceFit.Travel
open Finset SimpleGraph
open scoped Classical

open Cube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Type*} [Fintype D] {L t : ℕ} {h : ℝ}

variable {A M Ω : Type*} [AddCommGroup A] [AddCommGroup M]
    {π : E →+ A} {j : M →+ A} {g : ℕ → D → E}
    {p : ℕ → Ω → M} {σ : ℕ → Ω → D → ℚ} {r : ℝ}

variable [Fintype M] [Fintype Ω] {V : Type*} {G : SimpleGraph V}
    {X Y : Finset V} {P Q : V → V → Prop} {z w : M → V}
    {s : ℝ} {δ : A} {l k : ℕ}


theorem Grid.density (f : Grid g π j p σ t)
    (b : Bound g t L h r) (hit : Hits π j p t k δ s)
    (nx : Neighbors G X P z π j δ (r+s) l) (ny : Neighbors G Y Q w π j δ (r+s) l)
    (hd : L < Fintype.card D) (hk : 0 < k) (hl : 0 < l)
    {a : ℕ} (many : 2^Fintype.card D ≤ a*k)
    (fill : Fintype.card M ≤ l * X.card) (eq : X.card = Y.card) (n : ℕ) :
    (pairs G X Y P Q).card * (L^2)^n ≤
      2*a*t*(4*n*Fintype.card D)^n*(X.card*Y.card) := by
  have sz : Fintype.card M * 2^Fintype.card D ≤ a*(l*k)*X.card :=
    (Nat.mul_le_mul fill many).trans (le_of_eq (by ring))
  exact f.frame.density b (hit.enough nx) (hit.enough ny) hd (Nat.mul_pos hl hk) sz eq n

theorem Grid.budget (f : Grid g π j p σ t)
    (b : Bound g t L h r) (hit : Hits π j p t k δ s)
    (nx : Neighbors G X P z π j δ (r+s) l)
    (hd : L < Fintype.card D) (hk : 0 < k) (hl : 0 < l) (pos : 0 < L)
    {a m : ℕ} (many : 2^Fintype.card D ≤ a*k)
    (fill : Fintype.card M ≤ l * X.card) (n : ℕ)
    (price : a*t*(4*n*Fintype.card D)^n*X.card ≤ m*(L^2)^n) :
    Fits G X P m := by
  apply (f.frame.route b (hit.enough nx)).budget hd (Nat.mul_pos hl hk) pos n
  calc
    _ ≤ t*(l*X.card)*((4*n*Fintype.card D)^n*(a*k)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ fill) (Nat.mul_le_mul_left _ many)
    _ = l*k*(a*t*(4*n*Fintype.card D)^n*X.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ price
    _ = _ := by ring

end Erdos917.TraceFit.Travel
