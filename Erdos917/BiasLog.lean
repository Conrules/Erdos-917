import Erdos917.BiasSelection

/-!
# A cube root logarithmic gain in the size of a private selection
-/

namespace Erdos917.Bias
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

open Draw Real

variable {V : Type*} [Fintype V] {A N : V → Finset V} {R : V → V → Finset V}
  {k L : ℝ} {x y z : V} {t : ℕ} {m n : ℝ}

def coefficient (L : ℝ) : ℝ := 15000+5*L

theorem coefficient_pos (hL : 1 ≤ L) : 0 < coefficient L := by
  unfold coefficient
  linarith

theorem log_volume (ht : 1 ≤ t) (hL : 1 ≤ L) :
    log (volume (standard t ht) (L^t)) ≤ coefficient L*(t:ℝ)^3 := by
  have lp : 0 < L := by linarith
  have tp : (1:ℝ) ≤ t := by exact_mod_cast ht
  have pos : (0:ℝ) < t := zero_lt_one.trans_le tp
  unfold volume budget standard coefficient
  dsimp
  push_cast
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_pow,log_exp,log_exp]
  push_cast
  have f : (t:ℝ) ≤ (t:ℝ)^3 := le_self_pow₀ tp (by decide)
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),log_le_sub_one_of_pos pos,
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos lp) pos.le,
    f,mul_le_mul_of_nonneg_left f lp.le,tp]

theorem volume_ok (ht : 1 ≤ t) (hL : 1 ≤ L) (hk : 0 < k) (hn : 0 < n)
    (cap : coefficient L*(t:ℝ)^3 ≤ log (n/k)) :
    volume (standard t ht) (L^t)*k ≤ n := by
  have lp : 0 < L := by linarith
  have d := (standard t ht).pos
  have v := budget_pos (standard t ht)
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
      coefficient L*(1+40960*L^2*m*k/(Fintype.card V:ℝ))^3 := by
  have hn : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr n
  have kp : 0 < k := by linarith
  let x := 40960*L^2*m*k/(Fintype.card V:ℝ)
  let t := ⌊x⌋₊ + 1
  have ht : 1 ≤ t := Nat.succ_pos _
  have low : x < (t:ℝ) := by simpa [t] using Nat.lt_floor_add_one x
  have high : (t:ℝ) ≤ 1+x := by
    unfold t
    push_cast
    linarith only [Nat.floor_le (by unfold x; positivity : 0 ≤ x)]
  by_contra! fail
  have e := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) high 3) (coefficient_pos hL).le
  have cap := volume_ok ht hL kp hn (e.trans fail)
  have test := selection ht hL hk n scale cap sym off size (small t ht) dense
  exact low.not_ge ((le_div_iff₀ hn).mpr test)

theorem obstruction (hL : 1 ≤ L) (hk : 1 ≤ k) (hm : 0 ≤ m)
    (n : 0 < Fintype.card V) (scale : (Fintype.card V:ℝ) ≤ k^2)
    (sym : ∀ x z, R x z = R z x) (off : ∀ x, R x x = ∅)
    (size : ∀ x z, ((R x z).card:ℝ) ≤ k)
    (small : ∀ t : ℕ, 1 ≤ t → Capacity N R (Fin t) m)
    (pass : coefficient L*(1+40960*L^2*m*k/(Fintype.card V:ℝ))^3 ≤
      log ((Fintype.card V:ℝ)/k)) :
    L*length N < 2*(Fintype.card V:ℝ)^2 :=
  lt_of_not_ge fun e => (necessary hL hk hm n scale sym off size small e).not_ge pass

end

end Erdos917.Bias
