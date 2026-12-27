import Erdos917.QuadraticPacket

/-!
# Enlarging the checked quadratic space

We add nine independent coordinates after the original seven.
Projection and extension by zero preserve every old code, so all
previously justified rows can be used unchanged.
-/

namespace Erdos917.Slots
open Radix Finset
noncomputable section

abbrev Wide := Form 415 id Values.y

def Values.low (v : Values) : Values :=
  ⟨v.x,fun i => if i < 7 then v.aux i else 0⟩

theorem Values.low_agrees (v : Values) {i : ℕ} (hi : i < 406) :
    v.low.y i = v.y i := by
  by_cases h : i < 399
  · simp only [y,if_pos h,low]
  simp only [y,if_neg h,low,if_pos (show i - 399 < 7 by omega)]

theorem pad {p : Code} {v : Values} {a : ℝ}
    (u : Represents width 406 id v.low.y p a) :
    Represents width 415 id v.y p a := by
  obtain ⟨f,b,c,d⟩ := u
  let g : ℕ → ℤ := fun i => if i < 406 then f i else 0
  have sub : range 406 ⊆ range 415 := range_mono (by decide)
  refine ⟨g,?_,?_,?_⟩
  · intro i _
    by_cases hi : i < 406
    · simpa only [g,if_pos hi] using b i hi
    simp [g,hi]
  · rw [← sum_subset sub (by
      intro i _ hi
      simp only [mem_range] at hi
      simp [g,hi])]
    refine c.trans (sum_congr rfl fun i hi => ?_)
    simp only [g,if_pos (mem_range.mp hi)]
  rw [← sum_subset sub (by
    intro i _ hi
    simp only [mem_range] at hi
    simp [g,hi])]
  refine d.trans (sum_congr rfl fun i hi => ?_)
  simp only [g,if_pos (mem_range.mp hi),v.low_agrees (mem_range.mp hi)]

def widen (p : Quad) : Wide := ⟨p.code,fun v => p.eval v.low,fun v => pad (p.valid v.low)⟩

@[simp] theorem eval_widen (p : Quad) (v : Values) : (widen p).eval v = p.eval v.low := rfl

def aux16 (i : ℕ) : Wide :=
  if h : i < 16 then
    ⟨.unit width (399+i),fun v => v.aux i,fun v => by
      rw [← v.aux_eq i]
      exact Represents.unit (i := 399+i) (by omega)⟩
  else 0

theorem eval_aux16 (v : Values) {i : ℕ} (hi : i < 16) : (aux16 i).eval v = v.aux i := by
  rw [aux16,dif_pos hi]

def Values.WideBounded (v : Values) : Prop :=
  v.low.Bounded ∧ (∀ i, 7 ≤ i → i < 16 → 0 ≤ v.aux i ∧ v.aux i ≤ v.x 0 * v.x 0)

theorem Values.wide_bounds {v : Values} (h : v.WideBounded) :
    ∀ i < 415, 0 ≤ v.y i ∧ v.y i ≤ v.x 0 * v.x 0 := by
  intro i hi
  by_cases small : i < 406
  · rw [← v.low_agrees small]
    exact bounds h.1 _ small
  rw [y,if_neg (by omega)]
  exact h.2 _ (by omega) (by omega)

def wideResidual (scale target r : ℕ) (proofSum : Wide) : Wide :=
  (10000*scale) • aux16 0 - (target*scale+415*r) • widen (X 0 * X 0) - proofSum

theorem wide_residual_bound {v : Values} (bounded : v.WideBounded) {scale target r : ℕ}
    {proofSum : Wide} (non : 0 ≤ proofSum.eval v) (pos : 0 < scale)
    (ok : (wideResidual scale target r proofSum).code.check width 415 r = true) :
    (target : ℝ) * (v.x 0 * v.x 0) ≤ 10000 * v.aux 0 := by
  have h := ((wideResidual scale target r proofSum).valid v).lower ok (Values.wide_bounds bounded)
  simp only [wideResidual,Form.eval_sub,Form.eval_scale,eval_widen,eval_product,
    eval_x v.low (by decide : 0 < 17),eval_aux16 v (by decide : 0 < 16)] at h
  simp only [Values.low] at h
  push_cast at h
  apply le_of_mul_le_mul_left _ (show 0 < (scale : ℝ) by exact_mod_cast pos)
  linarith only [h,non]

end
end Erdos917.Slots
