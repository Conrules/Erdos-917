import Erdos917.VariationIndependent
import Erdos917.VariationVolume
import Erdos917.SelectorObstruction

/-!
# A private selection via two opposite variations
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

open Draw
open Selector (Spot Good copies weight mixed_bound cost_bound project
  retained choose_sample link_bound trim_sub)

variable {V : Type*} [Fintype V] {A N : V → Finset V} {R : V → V → Finset V}
  {k L : ℝ} {x y z : V} {t : ℕ} {m : ℝ}

theorem large {f : Fin t → V} (h : Good A R L k f t)
    (ht : 1 ≤ t) (hL : 1 ≤ L) (hk : 1 ≤ k)
    (n : 0 < Fintype.card V) (scale : (Fintype.card V:ℝ) ≤ k^2)
    (cap : volume (rates t ht) (L^t)*k ≤ (Fintype.card V:ℝ))
    (sub : ∀ x, A x ⊆ N x) (sym : ∀ x z, R x z = R z x) (off : ∀ x, R x x = ∅)
    (small : Capacity N R (Fin t) m) :
    (t:ℝ)*Fintype.card V ≤ 35840*L^2*m*k := by
  let d := rates t ht
  let s := ((core A f).card:ℝ)
  let F := copies A sym f (core A f)
  have eq : (Fintype.card (Fin t):ℝ) = d.t := by rw [Fintype.card_fin]; rfl
  have np : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr n
  have kp : 0 < k := by linarith
  have lp : 0 < L := by linarith
  have vp := one_le_pow₀ hL (n:=t)
  have sp : 0 < s := pos_of_mul_pos_right (np.trans_le h.mass) (by positivity)
  have vert : (Fintype.card (Spot (Fin t) (core A f)):ℝ) = d.t*s := by
    rw [Fintype.card_prod,Nat.cast_mul,Fintype.card_coe,eq]
  have bound := scaled vp kp sp h.mass scale cap
  have cost := cost_weight np hL kp sp bound h.cost (cost_bound A sym eq f)
  have exc : F.exceptions ≤ 72*d.t^6*L^2*k^3*(L^t)^2 := by
    have r := mixed_bound A sym f (core A f)
    rw [Fintype.card_fin] at r
    refine r.trans ?_
    change _ ≤ 72*(t:ℝ)^6*L^2*k^3*(L^t)^2
    exact (mul_le_mul_of_nonneg_left h.error (by positivity : 0 ≤ 3*(t:ℝ)^3)).trans_eq
      (by ring)
  have rare := rare_weight np hL kp sp (by positivity) h.mass cap exc
  have wp : 0 < weight L k s (Fintype.card V) := by unfold weight; positivity
  obtain ⟨U,free,large⟩ := Variation.independent_large F d (enough ht) wp (cap_weight hL kp sp bound)
    (by rw [vert]; exact cost) (by rw [vert]; exact rare)
  rw [vert] at large
  have gain := large.trans
    (mul_le_mul_of_nonneg_left (project sub off small free) (by norm_num))
  unfold weight at gain
  field_simp at gain
  change d.t*(Fintype.card V:ℝ) ≤ _
  linarith only [gain]

/-- A dense table with few conflicts per pair admits many simultaneous private choices. -/
theorem selection (ht : 1 ≤ t) (hL : 1 ≤ L) (hk : 1 ≤ k)
    (n : 0 < Fintype.card V) (scale : (Fintype.card V:ℝ) ≤ k^2)
    (cap : volume (rates t ht) (L^t)*k ≤ (Fintype.card V:ℝ))
    (sym : ∀ x z, R x z = R z x) (off : ∀ x, R x x = ∅)
    (size : ∀ x z, ((R x z).card:ℝ) ≤ k)
    (small : Capacity N R (Fin t) m) (dense : 2*(Fintype.card V:ℝ)^2 ≤ L*length N) :
    (t:ℝ)*Fintype.card V ≤ 35840*L^2*m*k := by
  have left := retained hL hk size dense
  obtain ⟨f,h⟩ := choose_sample (Fin t) (Fintype.card_fin t) ht hL hk size
    (link_bound N R hL hk) n scale left
  exact large h ht hL hk n scale cap (fun _ _ e => trim_sub e) sym off small

end

end Erdos917.Variation
