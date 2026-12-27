import Erdos917.ExteriorBase

/-!
# Eliminating the size of a private common neighborhood

The shifted order n is the number of vertices plus two.
The cutoff for small shores is deliberately loose. The error term
from screening is already sufficient to pay for both vertices.
-/

namespace Erdos917

def LinkAllowance (n b d g r f C B : ℝ) : Prop :=
  ∀ k : ℝ, 0 ≤ k → k ≤ 64 →
    0 ≤ 4*(C+0.0001*n^2-n*b-r*(d-b)-f*(g-b)+k*B) + (b+(1+k)*f)^2 -
      (1+k)*(4*f*(n+r-d-g)+f^2)

variable {n b d g r f C B : ℝ}

theorem LinkAllowance.mono {B' : ℝ} (h : LinkAllowance n b d g r f C B) (le : B ≤ B') :
    LinkAllowance n b d g r f C B' := by
  intro k hk km
  linarith only [h k hk km,mul_le_mul_of_nonneg_left le hk]

theorem LinkAllowance.empty (floor : n*b+r*(d-b) ≤ C) (money : 0 ≤ B) :
    LinkAllowance n b d g r 0 C B := by
  intro k hk _
  linarith only [floor,mul_nonneg hk money,sq_nonneg n,sq_nonneg b]

theorem LinkAllowance.small (big : 2000000 ≤ n)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hg : 0 ≤ g) (cap : g ≤ n)
    (floor : n*b+r*(d-b) ≤ C) (money : 0 ≤ B)
    (few : r ≤ 2) (hf : 0 ≤ f) (fit : f ≤ r) : LinkAllowance n b d g r f C B := by
  intro k hk km
  have pos : 0 ≤ n := by linarith only [big]
  have limit : f ≤ 2 := le_trans fit few
  have cheap : f*(g-b) ≤ 2*n :=
    (mul_le_mul_of_nonneg_left ((sub_le_self g hb).trans cap) hf).trans
      (mul_le_mul_of_nonneg_right limit pos)
  have short : 4*f*(n+r-d-g)+f^2 ≤ 8*(n+2)+4 := by
    have step : n+r-d-g ≤ n+2 := by linarith only [hd,hg,few]
    linarith only [mul_le_mul_of_nonneg_left step hf,
      mul_le_mul_of_nonneg_right limit (show 0 ≤ n+2 by positivity),
      pow_le_pow_left₀ hf limit 2]
  have total : (1+k)*(4*f*(n+r-d-g)+f^2) ≤ 65*(8*(n+2)+4) :=
    (mul_le_mul_of_nonneg_left short (by positivity : 0 ≤ 1+k)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [km]) (by positivity))
  linarith only [total,cheap,floor,mul_nonneg hk money,big,
    mul_le_mul_of_nonneg_right big pos,sq_nonneg (b+(1+k)*f)]

end Erdos917