import Erdos917.VariationLinear
import Erdos917.VariationFailed

/-!
# Bounding triangle weight at a fixed conflict threshold
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge Draw Real
open Selector (Spot row link copies flagged trim mem_link trim_sub weight)

variable {V I : Type*} [Fintype V] {A N : V → Finset V} {R : V → V → Finset V}
  {k L H q n s v m : ℝ} {x y z : V} {t : ℕ} {f : I → V} {W : Finset V}
  {sym : ∀ x z, R x z = R z x}

variable {d : Rates}

theorem scarce_aux (hn : 0 < n) (hk : 0 < k) (hs : 0 < s) (hv : 1 ≤ v)
    (hL : 1 ≤ L) (mass : n ≤ 2*v*s) (nn : 0 ≤ H)
    (thin : volume d v*H ≤ 16*L*n*k^2) :
    2*d.t*exp d.b^3*n^2*H ≤ 256^2*L^4*k^2*s^3 := by
  have vp : 0 < v := by linarith
  have lp : 0 < L := by linarith
  have a := (mul_le_mul_of_nonneg_right (volume_cubic d hv) nn).trans thin
  have b := pow_le_pow_left₀ hn.le mass 3
  apply le_of_mul_le_mul_left _ (show 0 < v^3 by positivity)
  linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg n),
    mul_le_mul_of_nonneg_left b (show 0 ≤ 16*L*k^2 by positivity),
    mul_le_mul_of_nonneg_right (le_self_pow₀ hL (by decide : (4:ℕ) ≠ 0))
      (show 0 ≤ k^2*v^3*s^3 by positivity),
    (show 0 < L*k^2*v^3*s^3 by positivity)]

theorem scarce_weight (hn : 0 < n) (hk : 0 < k) (hs : 0 < s) (hv : 1 ≤ v)
    (hL : 1 ≤ L) (mass : n ≤ 2*v*s) (nn : 0 ≤ H)
    (thin : volume d v*H ≤ 16*L*n*k^2) :
    2*(weight L k s n*exp d.b)^3*(d.t^2*H) ≤ d.t*s*weight L k s n := by
  have lp : 0 < L := by linarith
  have tp := d.pos
  have u := scarce_aux hn hk hs hv hL mass nn thin
  unfold weight
  field_simp
  linarith only [u]

theorem conflicting_mass {I : Type*} [Fintype I] [LinearOrder I]
    {f : I → V} {w : Spot I W → ℝ} {U : Finset (Spot I W)} {a : ℝ}
    (eq : (Fintype.card I:ℝ) = d.t)
    (h : Best (copies A sym f W) d a U w) (ha : 0 < a)
    (cap : 2*d.t*(a*exp d.b) ≤ 1)
    (rare : d.t*(2*d.t*(a*exp d.b)^3*(copies A sym f W).exceptions) ≤ d.t*s*a)
    (big : d.t*s*a < 28*(∑ x, w x))
    (thin : 2*(a*exp d.b)^3*(d.t^2*H) ≤ d.t*s*a)
    (few : ∀ u, trianglesAt A R u ≤ H) : False := by
  have c := column_need h ha cap few
  rw [eq] at c
  have nn := total_nn (copies A sym f W).mixed h.non
  have cost := mixed_upper (copies A sym f W) h.non (h.bound ha)
  have u := mul_le_mul_of_nonneg_right (one_le_pow₀ d.size (n:=2)) (nn.trans cost)
  linarith only [c,big,u,rare,thin,sum_nonneg (s:=univ) (fun x _ => h.non x)]

end

end Erdos917.Variation
