import Erdos917.VariationSelection

/-!
# A nearly quadratic logarithmic test for simultaneous private selections
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

open Draw Real

variable {V : Type*} [Fintype V] {A N : V → Finset V} {R : V → V → Finset V}
  {k L : ℝ} {x y z : V} {t : ℕ} {m n : ℝ}

def coefficient (L : ℝ) : ℝ := 10000+5*L

theorem coefficient_pos (hL : 1 ≤ L) : 0 < coefficient L := by
  unfold coefficient
  linarith

theorem log_volume (ht : 1 ≤ t) (hL : 1 ≤ L) :
    log (volume (rates t ht) (L^t)) ≤ coefficient L*growth t := by
  have lp : 0 < L := by linarith
  have tp : (1:ℝ) ≤ t := by exact_mod_cast ht
  have pos : (0:ℝ) < t := zero_lt_one.trans_le tp
  have eq : (rates t ht).t = (t:ℝ) := rfl
  unfold volume coefficient
  rw [eq,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_pow,log_exp]
  push_cast
  have q := growth_large tp
  linarith only [q,tp,mul_le_mul_of_nonneg_left q lp.le,rate_le ht,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),log_le_sub_one_of_pos pos,
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos lp) pos.le]

theorem volume_ok (ht : 1 ≤ t) (hL : 1 ≤ L) (hk : 0 < k) (hn : 0 < n)
    (cap : coefficient L*growth t ≤ log (n/k)) :
    volume (rates t ht) (L^t)*k ≤ n := by
  have lp : 0 < L := by linarith
  have d := (rates t ht).pos
  apply (le_div_iff₀ hk).mp
  apply (Real.log_le_log_iff (by unfold volume; positivity) (by positivity)).mp
  exact (log_volume ht hL).trans cap

theorem necessary (hL : 1 ≤ L) (hk : 1 ≤ k) (hm : 0 ≤ m)
    (n : 0 < Fintype.card V) (scale : (Fintype.card V:ℝ) ≤ k^2)
    (sym : ∀ x z, R x z = R z x) (off : ∀ x, R x x = ∅)
    (size : ∀ x z, ((R x z).card:ℝ) ≤ k)
    (small : ∀ t : ℕ, 1 ≤ t → Capacity N R (Fin t) m)
    (dense : 2*(Fintype.card V:ℝ)^2 ≤ L*length N) :
    log ((Fintype.card V:ℝ)/k) <
      coefficient L*growth (1+35840*L^2*m*k/(Fintype.card V:ℝ)) := by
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
  have e := mul_le_mul_of_nonneg_left
    (growth_mono (show (1:ℝ) ≤ t by exact_mod_cast ht) high) (coefficient_pos hL).le
  have cap := volume_ok ht hL kp hn (e.trans fail)
  have test := selection ht hL hk n scale cap sym off size (small t ht) dense
  exact low.not_ge ((le_div_iff₀ hn).mpr test)

theorem obstruction (hL : 1 ≤ L) (hk : 1 ≤ k) (hm : 0 ≤ m)
    (n : 0 < Fintype.card V) (scale : (Fintype.card V:ℝ) ≤ k^2)
    (sym : ∀ x z, R x z = R z x) (off : ∀ x, R x x = ∅)
    (size : ∀ x z, ((R x z).card:ℝ) ≤ k)
    (small : ∀ t : ℕ, 1 ≤ t → Capacity N R (Fin t) m)
    (pass : coefficient L*growth (1+35840*L^2*m*k/(Fintype.card V:ℝ)) ≤
      log ((Fintype.card V:ℝ)/k)) :
    L*length N < 2*(Fintype.card V:ℝ)^2 :=
  lt_of_not_ge fun e => (necessary hL hk hm n scale sym off size small e).not_ge pass

end

end Erdos917.Variation
