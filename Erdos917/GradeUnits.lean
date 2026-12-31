import Erdos917.ColumnPower

/-!
# Dimensionless prices for a bridge rectangle
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

open Filter Topology

variable {a b p j n m U g u v w e E : ℕ}

/-- The two factors of the normalized quadratic bound. The terms z and
r are an inverse tuning parameter and the right private-set ratio. -/
noncomputable def pricePair (x P Q z r : ℝ) :=
  (x*z+(1+z)*P*(1-x))*((1+z)*x+(1+z)^2*(Q+r))

set_option maxHeartbeats 1200000 in
theorem price_units {a b p j m U g e : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (eq : e+U = a*b)
    (raw : (g^2*a*e)^2 ≤
      (g*a*e + g*(g+1)*p*U)*(g*(g+1)*a*e + (g+1)^2*a^2*(j+2*g^3*m))) :
    (e/(a*b))^2 ≤ pricePair (e/(a*b)) (p/a) (j/b) (1/g) (2*g^3*(m/b)) := by
  let L := g^2*a^2*b
  have pos : 0 < L := by unfold L; positivity
  have k : L*(e/(a*b)) = g^2*a*e := by unfold L; field_simp
  have c : L*(e/(a*b)*(1/g)+(1+1/g)*(p/a)*(1-e/(a*b))) = g*a*e+g*(g+1)*p*U := by
    rw [show U = a*b-e by linarith only [eq]]
    unfold L
    field_simp
  have d : L*((1+1/g)*(e/(a*b))+(1+1/g)^2*(j/b+2*g^3*(m/b))) =
      g*(g+1)*a*e+(g+1)^2*a^2*(j+2*g^3*m) := by
    unfold L
    field_simp
  rw [← k, ← c, ← d, mul_pow, mul_mul_mul_comm L _ L, ← sq] at raw
  exact (mul_le_mul_iff_right₀ (pow_pos pos 2)).mp raw


end Erdos917.ColumnElim
