import Erdos917.VariationFibers
import Erdos917.VariationLower

/-!
# A lower bound on triangles from one conflict column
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

variable [Fintype I] [LinearOrder I] {w : Spot I W → ℝ}

theorem hot_cell (non : ∀ v, 0 ≤ w v) (cap : ∀ v, w v ≤ q)
    (p b c : Spot I W) :
    triple (hot (copies A sym f W)) w p b c ≤
      triple (copies A sym f W).mixed w p b c + q^3*fiber A R f p b c := by
  have hq := (non p).trans (cap p)
  have nn := mul_nonneg (pow_nonneg hq 3) (fiber_nn A R f p b c)
  have nm := triple_nn (copies A sym f W).mixed non p b c
  rw [triple]
  split
  next hit =>
    by_cases mix : (copies A sym f W).mixed p b c
    · rw [triple,if_pos mix]
      exact le_add_of_nonneg_right nn
    obtain ⟨same,one⟩ := hot_link p b c hit mix
    rw [fiber,if_pos same,one,mul_one,pow_succ,sq]
    exact le_add_of_nonneg_of_le nm
      (mul_le_mul (mul_le_mul (cap p) (cap b) (non b) hq) (cap c) (non c)
        (mul_nonneg hq hq))
  exact add_nonneg nm nn

theorem hot_column (hq : 0 ≤ q) (non : ∀ v, 0 ≤ w v) (cap : ∀ v, w v ≤ q)
    (few : ∀ u, trianglesAt A R u ≤ H) :
    total (hot (copies A sym f W)) w ≤
      total (copies A sym f W).mixed w + q^3*((Fintype.card I:ℝ)^2*H) := by
  have h := sum_le_sum (s:=univ) fun p _ => sum_le_sum (s:=univ) fun b _ =>
    sum_le_sum (s:=univ) fun c _ => hot_cell (A:=A) (sym:=sym) (f:=f) non cap p b c
  simp only [sum_add_distrib,← mul_sum] at h
  exact h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (all_fibers A R f W few) (pow_nonneg hq _)))

theorem column_need {d : Rates} {a : ℝ} {U : Finset (Spot I W)}
    (h : Best (copies A sym f W) d a U w) (ha : 0 < a)
    (cap : 2*d.t*(a*exp d.b) ≤ 1)
    (few : ∀ u, trianglesAt A R u ≤ H) :
    45*(∑ x, w x) ≤
      2*((a*exp d.b)^3*(copies A sym f W).exceptions) +
      (a*exp d.b)^3*((Fintype.card I:ℝ)^2*H) := by
  have hc (v : Spot I W) : 2*w v ≤ 1 := by
    linarith only [h.bound ha v,cap,
      le_mul_of_one_le_left (by positivity : 0 ≤ a*exp d.b) d.size]
  have upper := hot_column (sym:=sym) (f:=f) (by positivity) h.non (h.bound ha) few
  linarith only [lower h ha hc,upper,mixed_upper (copies A sym f W) h.non (h.bound ha)]

end

end Erdos917.Variation
