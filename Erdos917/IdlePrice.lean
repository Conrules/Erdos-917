import Erdos917.IdleRows

/-!
# Two lower bounds for the factors in the exterior rectangle

A common neighbor of small cost forces a large reached set. Counting
all three services bounds the number of exterior vertices left over
on any specified shore. The two bounds use the same common neighbor.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c z : V}

theorem AnchorTriple.idle_prices (t : AnchorTriple F a b c)
    (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    {m₁ b₁ q₁ m₂ b₂ q₂ m₃ b₃ q₃ : ℕ}
    (_u₁ : ShoreData G F a (shore F a b c) m₁ b₁ q₁)
    (u₂ : ShoreData G F b (shore F b c a) m₂ b₂ q₂)
    (u₃ : ShoreData G F c (shore F c a b) m₃ b₃ q₃) (hz : z ∈ common3 F a b c) :
    (shore F a b c).card - (q₁ : ℝ) +
      (2*((common3 F a b c).card : ℝ)+(q₁+q₂+q₃ : ℝ)) - cost F 4 z ≤
      (reached G F a b c).card ∧
    cost F 4 a - (shore F a b c).card +
      ((Fintype.card V + 2 : ℝ) -
        2*(cost F 4 a+cost F 4 b+cost F 4 c+(common3 F a b c).card-(Fintype.card V + 2 : ℝ)) -
        (m₁+m₂+m₃ : ℝ) + (common3 F a b c).card) - cost F 4 z ≤
      (reached G F a b c).card + ((idle G F a b c).card : ℝ) - m₁ := by
  have a₂ := u₂.hit_bound t.rotate crit pair.narrow le
  have a₃ := u₃.hit_bound t.rotate.rotate crit pair.narrow le
  have count := t.contact_cost crit pair.narrow le hz
  have n := out_lack F z
  have s := ContactCount.sum_services t crit pair le
  have p := ContactCount.sum_inactive t crit pair.narrow le
  have cnt := idle_count G F a b c
  constructor
  · have raw : (shore F a b c).card + 2 * (common3 F a b c).card + q₂ + q₃ ≤
        lack F z + 4 + (reached G F a b c).card := by omega
    have cast : ((shore F a b c).card : ℝ) + 2 * (common3 F a b c).card + q₂ + q₃ ≤
        (lack F z : ℝ) + 4 + (reached G F a b c).card := by exact_mod_cast raw
    unfold cost
    linarith only [cast]
  have raw : lack F a + 3 * Fintype.card V + (common3 F a b c).card ≤
      (shore F a b c).card + 2*(lack F a + lack F b + lack F c + (common3 F a b c).card) +
      m₂ + m₃ + lack F z + (reached G F a b c).card + (idle G F a b c).card + 18 := by omega
  have cast : (lack F a : ℝ) + 3 * Fintype.card V + (common3 F a b c).card ≤
      ((shore F a b c).card : ℝ) + 2*(lack F a + lack F b + lack F c +
        (common3 F a b c).card : ℝ) +
      m₂ + m₃ + lack F z + (reached G F a b c).card + (idle G F a b c).card + 18 := by
    exact_mod_cast raw
  unfold cost
  linarith only [cast]

/-- Eliminate the excess e by a tangent to a square. Neither factor
on the right of the two lower bounds needs to be positive. -/
theorem idle_tangent {t b M x y e u L r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r)
    (ht : 0 ≤ t) (zero : 0 ≤ M) (prod : t*b ≤ M)
    (first : x-e ≤ t) (second : y-e ≤ b) (budget : u*e ≤ L) :
    2*r*u*(x+y) - (r*u)^2 - (x-y)^2 - 4*r*L ≤ 4*M := by
  have pay := mul_le_mul_of_nonneg_left budget hr
  have coef : 0 ≤ r*u := mul_nonneg hr hu
  have sq := sq_nonneg (r*u-(x+y-2*e))
  rcases le_or_gt 0 (x+y-2*e) with pos | neg
  · have step : (x-e)*(y-e) ≤ M := by
      rcases le_or_gt 0 (x-e) with lo | small
      · rcases le_or_gt 0 (y-e) with hi | neg
        · exact (mul_le_mul first second hi ht).trans prod
        exact (mul_nonpos_of_nonneg_of_nonpos lo neg.le).trans zero
      exact (mul_nonpos_of_nonpos_of_nonneg small.le (by linarith only [pos,small])).trans zero
    linarith only [pay,sq,step]
  linarith only [pay,zero,sq_nonneg (r*u),sq_nonneg (x-y),
    mul_nonpos_of_nonneg_of_nonpos coef neg.le]

end Erdos917
