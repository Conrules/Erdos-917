import Erdos917.VariationShort
import Erdos917.VariationColumn

/-!
# A linear logarithmic scale when one-column triangles are scarce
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

def linearRates (t : ℕ) (ht : 1 ≤ t) : Rates :=
  trimmed (standard t ht) (100*t) (by change 100*(t:ℝ) ≤ ((100*t:ℕ):ℝ); push_cast; exact le_rfl)
    (show 100*t ≤ 1000*t by omega)

def linearRate (L : ℝ) : ℝ := 310+5*log L

theorem linear_pos (hL : 1 ≤ L) : 0 < linearRate L := by
  unfold linearRate
  linarith only [log_nonneg hL]

theorem linear_volume (ht : 1 ≤ t) (hL : 1 ≤ L) :
    volume (linearRates t ht) (L^t) ≤ exp (linearRate L*t) := by
  have lp : 0 < L := by linarith
  have tp : (1:ℝ) ≤ t := by exact_mod_cast ht
  have pos : (0:ℝ) < t := zero_lt_one.trans_le tp
  have eq : (linearRates t ht).t = (t:ℝ) := rfl
  have eb : ((linearRates t ht).b:ℝ) = 100*(t:ℝ) := by
    change ((100*t:ℕ):ℝ) = _
    push_cast
    rfl
  unfold volume linearRate
  rw [eq]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_exp,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_pow,log_exp,eb]
  push_cast
  linarith only [tp,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),log_le_sub_one_of_pos pos]

theorem volume_cubic (d : Rates) (hv : 1 ≤ v) :
    d.t*v^3*exp d.b^3 ≤ volume d v := by
  have vp := zero_lt_one.trans_le hv
  have tp := d.pos
  have a : v^3 ≤ v^5 := pow_le_pow_right₀ hv (by decide : 3 ≤ (5:ℕ))
  have b := mul_le_mul_of_nonneg_right (one_le_pow₀ d.size (n:=6))
    (show 0 ≤ d.t*v^5 by positivity)
  unfold volume
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [b,mul_le_mul_of_nonneg_left a tp.le,(show 0 < d.t*v^5 by positivity)]

end

end Erdos917.Variation
