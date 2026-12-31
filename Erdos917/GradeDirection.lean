import Erdos917.GradeRows
import Erdos917.GradeScale

/-!
# A finite directional bound on the marked edge count
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  {P : I → Finset X} {Q : J → Finset Y} {N M : Y → Finset X}
  {U g n m u v w e : ℕ}

set_option maxHeartbeats 1000000 in
theorem blank_direction (hU : 0 < U)
    (deficit : Fintype.card X * Fintype.card Y ≤ U + ∑ y, (M y).card)
    (he : e + U + 4*(g+1)*n*Fintype.card Y ≤ Fintype.card X * Fintype.card Y)
    (cert : ∀ y, ∀ x ∈ M y, ∃ i j L Z, Cut M (P i) (Q j) y x L Z)
    (p : PrivateBound (fun i => (P i : Set X)) n)
    (q : PrivateBound (fun j => (Q j : Set Y)) m) (hg : 1 ≤ g)
    (slope : w+u^2+v^2*(g+1) ≤ 2*u*v*g) :
    g*w*Fintype.card X*e ≤
      g*(g+1)*Fintype.card I*U*u^2 +
        v^2*(g+1)^2*(Fintype.card X)^2*(Fintype.card J+2*g^3*m) := by
  let a := Fintype.card X
  let b := Fintype.card Y
  let Z := ∑ x, rowScale M U x
  have fee (i : I) (x : X) (_ : x ∈ P i) :
      rowScale M U x * missedWeight M (fun _ => u) x ≤ U^2*u^2 := by
    rw [missed_const, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (exposure_cost _ _ _)
  have raw := weighted_missing (r := rowScale M U) (H := a*(2*U)) (v := v) (w := fun _ => w)
    (D := fun _ => U^2*u^2) (fun x => exposure_cap _ _ _) fee cert p q
    (show 1 ≤ g+1 by omega) hg (g+1) (fun _ => slope)
  simp only [Nat.add_sub_cancel, sum_const, card_univ, smul_eq_mul] at raw
  have le : (∑ x, blanks M x) ≤ U := by
    have eq := blanks_total M
    omega
  have lower : a^2*U ≤ Z := exposure_sum _ le
  let A := g^2*w
  let B := (g+1)*g^2*Fintype.card I*u^2
  let C := (g+1)*v^2*perRow g (g+1) m (Fintype.card J)
  have upper : A*b*Z ≤ A*(a*U^2) + 4*A*(g+1)*n*a*b*U + B*U^2 + C*Z := by
    have h := Nat.mul_le_mul_left (g^2) (mass_floor M U w)
    unfold A B C Z b
    unfold a at raw ⊢
    linarith only [h,raw]
  have out := charge_scale hU lower upper he
  unfold A B C perRow at out
  rw [Nat.add_sub_cancel] at out
  apply Nat.le_of_mul_le_mul_left _ hg
  unfold a at out
  linarith only [out]


end Erdos917.ColumnElim
