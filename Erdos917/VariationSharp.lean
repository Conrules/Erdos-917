import Erdos917.VariationCompact

/-!
# A sharper logarithmic obstruction to a private selection bound
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

open Draw Real

variable {V : Type*} [Fintype V] {A N : V → Finset V} {R : V → V → Finset V}
  {k L : ℝ} {x y z : V} {t : ℕ} {m n : ℝ}

def threshold (L x : ℝ) : ℝ := (310+5*log L)*x+3*growth x/40

theorem threshold_mono {x y : ℝ} (hL : 1 ≤ L) (hx : 1 ≤ x) (h : x ≤ y) :
    threshold L x ≤ threshold L y := by
  have p : 0 ≤ 310+5*log L := by linarith only [log_nonneg hL]
  unfold threshold
  linarith only [mul_le_mul_of_nonneg_left h p,growth_mono hx h]

theorem sharp_log_volume (ht : 1 ≤ t) (hL : 1 ≤ L) :
    log (volume (quickRates t ht) (L^t)) ≤ threshold L t := by
  have lp : 0 < L := by linarith
  have tp : (1:ℝ) ≤ t := by exact_mod_cast ht
  have pos : (0:ℝ) < t := zero_lt_one.trans_le tp
  have eq : (quickRates t ht).t = (t:ℝ) := rfl
  unfold volume threshold
  rw [eq,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_pow,log_exp]
  push_cast
  linarith only [tp,quick_le ht,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),log_le_sub_one_of_pos pos]

theorem sharp_volume_ok (ht : 1 ≤ t) (hL : 1 ≤ L) (hk : 0 < k) (hn : 0 < n)
    (cap : threshold L t ≤ log (n/k)) :
    volume (quickRates t ht) (L^t)*k ≤ n := by
  have lp : 0 < L := by linarith
  have d := (quickRates t ht).pos
  apply (le_div_iff₀ hk).mp
  apply (Real.log_le_log_iff (by unfold volume; positivity) (by positivity)).mp
  exact (sharp_log_volume ht hL).trans cap

theorem sharp_necessary (hL : 1 ≤ L) (hk : 1 ≤ k) (hm : 0 ≤ m)
    (n : 0 < Fintype.card V) (scale : (Fintype.card V:ℝ) ≤ k^2)
    (sym : ∀ x z, R x z = R z x) (off : ∀ x, R x x = ∅)
    (size : ∀ x z, ((R x z).card:ℝ) ≤ k)
    (small : ∀ t : ℕ, 1 ≤ t → Capacity N R (Fin t) m)
    (dense : 2*(Fintype.card V:ℝ)^2 ≤ L*length N) :
    log ((Fintype.card V:ℝ)/k) <
      threshold L (1+35840*L^2*m*k/(Fintype.card V:ℝ)) := by
  have hn : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr n
  have kp : 0 < k := by linarith
  let x := 35840*L^2*m*k/(Fintype.card V:ℝ)
  let t := ⌊x⌋₊ + 1
  have ht : 1 ≤ t := Nat.succ_pos _
  have low : x < (t:ℝ) := by simpa [t] using Nat.lt_floor_add_one x
  have high : (t:ℝ) ≤ 1+x := by
    unfold t
    push_cast
    linarith only [Nat.floor_le (by unfold x; positivity : 0 ≤ x)]
  by_contra! fail
  have e := threshold_mono hL (show (1:ℝ) ≤ t by exact_mod_cast ht) high
  have cap := sharp_volume_ok ht hL kp hn (e.trans fail)
  have test := compact_selection ht hL hk n scale cap sym off size (small t ht) dense
  exact low.not_ge ((le_div_iff₀ hn).mpr test)

theorem sharp_obstruction (hL : 1 ≤ L) (hk : 1 ≤ k) (hm : 0 ≤ m)
    (n : 0 < Fintype.card V) (scale : (Fintype.card V:ℝ) ≤ k^2)
    (sym : ∀ x z, R x z = R z x) (off : ∀ x, R x x = ∅)
    (size : ∀ x z, ((R x z).card:ℝ) ≤ k)
    (small : ∀ t : ℕ, 1 ≤ t → Capacity N R (Fin t) m)
    (pass : threshold L (1+35840*L^2*m*k/(Fintype.card V:ℝ)) ≤
      log ((Fintype.card V:ℝ)/k)) :
    L*length N < 2*(Fintype.card V:ℝ)^2 :=
  lt_of_not_ge fun e => (sharp_necessary hL hk hm n scale sym off size small e).not_ge pass

end

end Erdos917.Variation
