import Erdos917.VariationScarce

/-!
# Dense eligibility forces a column with many ordered conflict triangles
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

open Selector (retained choose_sample link_bound)

theorem linear_selection (ht : 1 ≤ t) (hL : 1 ≤ L) (hk : 1 ≤ k)
    (n : 0 < Fintype.card V) (scale : (Fintype.card V:ℝ) ≤ k^2)
    (cap : exp (linearRate L*t)*k ≤ (Fintype.card V:ℝ))
    (sym : ∀ x z, R x z = R z x) (off : ∀ x, R x x = ∅)
    (size : ∀ x z, ((R x z).card:ℝ) ≤ k)
    (small : Capacity N R (Fin t) m) (dense : 2*(Fintype.card V:ℝ)^2 ≤ L*length N)
    (nn : 0 ≤ H)
    (thin : exp (linearRate L*t)*H ≤ 16*L*Fintype.card V*k^2)
    (few : ∀ u, trianglesAt (trim N R L k) R u ≤ H) :
    (t:ℝ)*Fintype.card V ≤ 35840*L^2*m*k := by
  have left := retained hL hk size dense
  obtain ⟨f,h⟩ := choose_sample (Fin t) (Fintype.card_fin t) ht hL hk size
    (link_bound N R hL hk) n scale left
  have bounds := linear_volume ht hL
  have kp := zero_lt_one.trans_le hk
  have np : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr n
  by_contra! fail
  obtain ⟨sp,wp,ce,rare,U,w,best,mass⟩ := failed_sample (d:=linearRates t ht)
    rfl h hL hk n scale ((mul_le_mul_of_nonneg_right bounds kp.le).trans cap)
    (fun _ _ e => trim_sub e) sym off small fail
  have u := scarce_weight np kp sp (one_le_pow₀ hL (n:=t)) hL h.mass nn
    ((mul_le_mul_of_nonneg_right bounds nn).trans thin)
  exact conflicting_mass (by rw [Fintype.card_fin]; rfl) best wp ce rare mass u few

def stage (L m k n : ℝ) := exp (linearRate L*(1+35840*L^2*m*k/n))

theorem stage_pos (L m k n : ℝ) : 0 < stage L m k n := exp_pos _

theorem conflict_column (hL : 1 ≤ L) (hk : 1 ≤ k) (hm : 0 ≤ m)
    (n : 0 < Fintype.card V) (scale : (Fintype.card V:ℝ) ≤ k^2)
    (cap : stage L m k (Fintype.card V)*k ≤ (Fintype.card V:ℝ))
    (sym : ∀ x z, R x z = R z x) (off : ∀ x, R x x = ∅)
    (size : ∀ x z, ((R x z).card:ℝ) ≤ k)
    (small : ∀ t : ℕ, 1 ≤ t → Capacity N R (Fin t) m)
    (dense : 2*(Fintype.card V:ℝ)^2 ≤ L*length N) :
    ∃ u, 16*L*Fintype.card V*k^2 <
      stage L m k (Fintype.card V)*trianglesAt (trim N R L k) R u := by
  have hn : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr n
  have kp := zero_lt_one.trans_le hk
  have lp := zero_lt_one.trans_le hL
  let x := 35840*L^2*m*k/(Fintype.card V:ℝ)
  let t := ⌊x⌋₊ + 1
  have ht : 1 ≤ t := Nat.succ_pos _
  have low : x < (t:ℝ) := by simpa [t] using Nat.lt_floor_add_one x
  have high : (t:ℝ) ≤ 1+x := by
    unfold t
    push_cast
    linarith only [Nat.floor_le (by unfold x; positivity : 0 ≤ x)]
  have v : exp (linearRate L*t) ≤ stage L m k (Fintype.card V) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left high (linear_pos hL).le)
  have p := stage_pos L m k (Fintype.card V)
  let H := 16*L*Fintype.card V*k^2/stage L m k (Fintype.card V)
  have nn : 0 ≤ H := by unfold H; positivity
  have fit : exp (linearRate L*t)*H ≤ 16*L*Fintype.card V*k^2 :=
    (mul_le_mul_of_nonneg_right v nn).trans_eq (mul_div_cancel₀ _ p.ne')
  by_contra! few
  have test := linear_selection ht hL hk n scale
    ((mul_le_mul_of_nonneg_right v kp.le).trans cap) sym off size (small t ht) dense nn fit
    (fun u => (le_div_iff₀' p).mpr (few u))
  exact low.not_ge ((le_div_iff₀ hn).mpr test)

end

end Erdos917.Variation
