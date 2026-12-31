import Erdos917.BiasScale

/-!
# Changing the mark probability on a specified set of vertices
-/

namespace Erdos917.Bias
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

open Real Draw

variable {V : Type*} [Fintype V] {w : V → ℝ} {d : Rates} {x : V} {S T : Finset V}

/-- A mark has the same likelihood ratio at every vertex of positive weight.
The formula also works at a vertex of weight zero. -/
def ratio (d : Rates) (w : V → ℝ) (x : V) (b : Bool) : ℝ :=
  if b then d.t*exp (4*d.b) else (1-d.t*w x)/(1-prior d w x)

def density (d : Rates) (w : V → ℝ) (S : Finset V) (f : V → Bool) : ℝ :=
  ∏ x ∈ S, ratio d w x (f x)

def capped (d : Rates) (w : V → ℝ) (S : Finset V) (f : V → Bool) : ℝ :=
  min (ceiling d) (density d w S f)

omit [Fintype V] in
theorem Light.ratio_zero (h : Light d w) (x : V) :
    0 ≤ ratio d w x false ∧ ratio d w x false ≤ 1 := by
  have u : 0 < 1-prior d w x := by linarith only [h.prior_half x]
  simp only [ratio,Bool.false_eq_true,if_false]
  exact ⟨div_nonneg (sub_nonneg.mpr (h.bound x)) u.le,
    (div_le_iff₀ u).mpr (by linarith only [h.raise x])⟩

omit [Fintype V] in
theorem Light.ratio_nn (h : Light d w) (x : V) (b : Bool) : 0 ≤ ratio d w x b := by
  cases b
  · exact (h.ratio_zero x).1
  exact mul_nonneg d.pos.le (exp_pos _).le

omit [Fintype V] in
theorem Light.density_nn (h : Light d w) (S : Finset V) (f : V → Bool) :
    0 ≤ density d w S f := prod_nonneg fun x _ => h.ratio_nn x (f x)

omit [Fintype V] in
theorem Light.capped_nn (h : Light d w) (S : Finset V) (f : V → Bool) :
    0 ≤ capped d w S f := le_min (ceiling_pos d).le (h.density_nn S f)

omit [Fintype V] in
theorem capped_le (d : Rates) (w : V → ℝ) (S : Finset V) (f : V → Bool) :
    capped d w S f ≤ budget d := (min_le_left _ _).trans (covers d)

omit [Fintype V] in
theorem Light.factor (h : Light d w) (S : Finset V) (x : V) (b : Bool) :
    coin (prior d w x) b * (if x ∈ S then ratio d w x b else 1) =
      coin (shifted d w S x) b := by
  by_cases u : x ∈ S
  · have nz : 1-prior d w x ≠ 0 := by linarith only [h.prior_half x]
    rw [if_pos u,shifted,if_pos u]
    cases b
    · simp only [coin,ratio,Bool.false_eq_true,if_false,mul_div_cancel₀ _ nz]
    simp only [coin,ratio,if_true,prior,base,exp_neg]
    field_simp
  simp [shifted,u]

theorem Light.law_eq (h : Light d w) (S : Finset V) (f : V → Bool) :
    law (prior d w) f*density d w S f = law (shifted d w S) f := by
  have step := prod_congr (s₁:=univ) rfl fun x _ => h.factor S x (f x)
  rw [prod_mul_distrib,← prod_filter] at step
  rw [show univ.filter (fun x => x ∈ S) = S by ext; simp] at step
  exact step

theorem Light.change (h : Light d w) (S : Finset V) (g : (V → Bool) → ℝ) :
    avg (prior d w) (fun f => density d w S f*g f) = avg (shifted d w S) g := by
  unfold avg
  simp only [← mul_assoc,h.law_eq]

theorem Light.unit (h : Light d w) (S : Finset V) :
    avg (prior d w) (density d w S) = 1 := by
  simpa only [mul_one,avg_const] using h.change S (fun _ => 1)

theorem Light.mean_le (h : Light d w) (S : Finset V) :
    avg (prior d w) (capped d w S) ≤ 1 :=
  (h.legal.mono (fun f => show capped d w S f ≤ density d w S f from min_le_right _ _)).trans
    (h.unit S).le

end

end Erdos917.Bias
