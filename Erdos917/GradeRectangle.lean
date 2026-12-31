import Erdos917.GradeDirection

/-!
# Optimizing the supporting direction for a bridge rectangle
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  {P : I → Finset X} {Q : J → Finset Y} {N M : Y → Finset X}
  {U g n m u v w e : ℕ}

def leftPrice (g a e p U : ℕ) := g*a*e + g*(g+1)*p*U

def rightPrice (g a e j m : ℕ) := g*(g+1)*a*e + (g+1)^2*a^2*(j+2*g^3*m)

set_option maxHeartbeats 1000000 in
/-- A finite quadratic inequality. Here e is the edge count after a
short-trace allowance, U bounds the missing entries, and g is free. -/
theorem blank_square (hU : 0 < U)
    (deficit : Fintype.card X * Fintype.card Y ≤ U + ∑ y, (M y).card)
    (he : e + U + 4*(g+1)*n*Fintype.card Y ≤ Fintype.card X * Fintype.card Y)
    (cert : ∀ y, ∀ x ∈ M y, ∃ i j L Z, Cut M (P i) (Q j) y x L Z)
    (p : PrivateBound (fun i => (P i : Set X)) n)
    (q : PrivateBound (fun j => (Q j : Set Y)) m) (hg : 1 ≤ g) :
    (g^2*Fintype.card X*e)^2 ≤
      leftPrice g (Fintype.card X) e (Fintype.card I) U *
      rightPrice g (Fintype.card X) e (Fintype.card J) m := by
  apply square_from_tests
  · unfold rightPrice
    intro h
    have z : g*(g+1)*Fintype.card X*e = 0 := by omega
    rw [show g*(g+1)*Fintype.card X*e =
      g^2*Fintype.card X*e+g*Fintype.card X*e by ring] at z
    omega
  intro u v
  unfold leftPrice rightPrice
  rcases le_total (u^2+v^2*(g+1)) (2*u*v*g) with lo|hi
  · obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le lo
    have H := blank_direction hU deficit he cert p q hg
      (show w+u^2+v^2*(g+1) ≤ 2*u*v*g by omega)
    have eq := congrArg (fun z => g*z*Fintype.card X*e) hw
    linarith only [eq,H]
  · have k := Nat.mul_le_mul_left (g*Fintype.card X*e) hi
    have c := Nat.zero_le (g*(g+1)*Fintype.card I*U*u^2)
    have d := Nat.zero_le ((g+1)^2*(Fintype.card X)^2*(Fintype.card J+2*g^3*m)*v^2)
    linarith only [k,c,d]


end Erdos917.ColumnElim
