import Erdos917.GradeRectangle
import Erdos917.GradeUnits

/-!
# Passing from an integer certificate to the density of marked entries
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  {P : I → Finset X} {Q : J → Finset Y} {N M : Y → Finset X}
  {U g n m e : ℕ}

/-- Lower the observed density by the cost of short left traces. -/
noncomputable def net (x z : ℝ) (g : ℕ) := x-4*((g:ℝ)+1)*z

/-- A certificate with the sizes of the six sets and the total number
of marks as its only inputs. -/
def PriceTest (a b p j n m E : ℕ) : Prop :=
  ∀ g : ℕ, 1 ≤ g →
    ∀ U e : ℕ, 0 < U → a*b ≤ U+E → e+U+4*(g+1)*n*b ≤ a*b →
      (g^2*a*e)^2 ≤ leftPrice g a e p U * rightPrice g a e j m

theorem price_test (cert : ∀ y, ∀ x ∈ M y, ∃ i j L Z, Cut M (P i) (Q j) y x L Z)
    (p : PrivateBound (fun i => (P i : Set X)) n)
    (q : PrivateBound (fun j => (Q j : Set Y)) m) :
    PriceTest (Fintype.card X) (Fintype.card Y) (Fintype.card I) (Fintype.card J)
      n m (∑ y, (M y).card) := by
  intro g hg U e pos defic he
  exact blank_square pos defic he cert p q hg

variable {a b p j E : ℕ}

set_option maxHeartbeats 1400000 in
theorem normalized_test (ha : 0 < a) (hb : 0 < b) (hg : 1 ≤ g)
    (le : E ≤ a*b) (test : PriceTest a b p j n m E)
    (pos : 0 < net (E/((a:ℝ)*b)) (((n:ℝ)+1)/a) g) :
    (net (E/((a:ℝ)*b)) (((n:ℝ)+1)/a) g)^2 ≤
      pricePair (net (E/((a:ℝ)*b)) (((n:ℝ)+1)/a) g) (p/(a:ℝ)) (j/(b:ℝ))
        (1/(g:ℝ)) (2*(g:ℝ)^3*(m/(b:ℝ))) := by
  have pa : (0:ℝ) < a := by exact_mod_cast ha
  have pb : (0:ℝ) < b := by exact_mod_cast hb
  have pg : (0:ℝ) < g := by exact_mod_cast hg
  have idn : net (E/((a:ℝ)*b)) (((n:ℝ)+1)/a) g =
      ((E:ℝ)-↑(4*(g+1)*(n+1)*b))/(a*b) := by
    unfold net
    push_cast
    field_simp
  rw [idn] at pos ⊢
  have Epos : 4*(g+1)*(n+1)*b < E := by
    have h := (div_pos_iff_of_pos_right (mul_pos pa pb)).mp pos
    exact_mod_cast (sub_pos.mp h)
  let e := E-4*(g+1)*(n+1)*b
  let U := a*b-E+4*(g+1)*b
  have du : a*b ≤ U+E := by unfold U; omega
  have he : e+U+4*(g+1)*n*b = a*b := by
    unfold e U
    rw [show 4*(g+1)*(n+1)*b = 4*(g+1)*n*b+4*(g+1)*b by ring] at Epos ⊢
    omega
  have raw := test g hg U e (by unfold U; positivity) du he.le
  unfold leftPrice rightPrice at raw
  rw [← Nat.cast_sub Epos.le]
  let U' := U+4*(g+1)*n*b
  have eq : e+U' = a*b := by unfold U'; omega
  have hu : U ≤ U' := Nat.le_add_right _ _
  have relaxed : (g^2*a*e)^2 ≤
      (g*a*e + g*(g+1)*p*U')*(g*(g+1)*a*e + (g+1)^2*a^2*(j+2*g^3*m)) :=
    raw.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hu) _))
  exact price_units (p := p) (j := j) (m := m) (e := e) (U := U') pa pb pg
    (by exact_mod_cast eq) (by exact_mod_cast relaxed)


end Erdos917.ColumnElim
