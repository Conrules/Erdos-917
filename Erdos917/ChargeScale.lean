import Erdos917.ChargeRates

/-!
# A dyadic choice for discarding vertices of high exposure
-/

namespace Erdos917.Charge
open Finset SimpleGraph
open scoped Classical

noncomputable section

variable {V : Type*} {d : Rates} {Y : Finset V} {w h : V → ℝ}

def stepSize (l : ℕ) : ℝ := 256*2^l

theorem step_pos (l : ℕ) : 0 < stepSize l := by unfold stepSize; positivity

theorem scale_sum {z : ℝ} (a : 0 ≤ z) (b : ℕ) :
    let u := ∑ l ∈ range b, if stepSize l < 2*z then stepSize l else 0
    u ≤ 4*z ∧ u ≤ stepSize b := by
  induction b with
  | zero => simp only [range_zero,sum_empty]; exact ⟨by positivity,(step_pos 0).le⟩
  | succ b ih =>
    have eq : stepSize (b+1) = 2*stepSize b := by unfold stepSize; rw [pow_succ]; ring
    dsimp only
    rw [sum_range_succ,eq]
    split <;> constructor <;> linarith [ih.1,ih.2,step_pos b]

theorem scale_cap (d : Rates) {l : ℕ} (hl : l < d.b) :
    stepSize l ≤ Real.exp (2*d.b) := by
  have a : (l:ℝ) < d.b := by exact_mod_cast hl
  have b : 8+(l:ℝ) ≤ 2*d.b := by linarith only [a,d.wide,d.size]
  calc
    stepSize l = (2:ℝ)^(8+l) := by rw [pow_add]; norm_num [stepSize]
    _ ≤ Real.exp 1^(8+l) := pow_le_pow_left₀ (by norm_num)
      (by linarith only [Real.add_one_le_exp 1]) _
    _ ≤ _ := by rw [← Real.exp_nat_mul,Real.exp_le_exp]; push_cast; linarith

theorem scale_average (w0 : ∀ v ∈ Y, 0 ≤ w v) (h0 : ∀ v ∈ Y, 0 ≤ h v) (d : Rates) :
    ∃ l ∈ range d.b, (d.b:ℝ)*stepSize l*(∑ v ∈ Y, if stepSize l < 2*h v then w v else 0) ≤
      4*∑ v ∈ Y, w v*h v := by
  let p (l : ℕ) := stepSize l*(∑ v ∈ Y, if stepSize l < 2*h v then w v else 0)
  have up : ∑ l ∈ range d.b, p l ≤ 4*∑ v ∈ Y, w v*h v := by
    unfold p
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro v hv
    have b := mul_le_mul_of_nonneg_right (scale_sum (h0 v hv) d.b).1 (w0 v hv)
    simp only [sum_mul,ite_mul,mul_ite,mul_zero,zero_mul] at b ⊢
    exact b.trans (le_of_eq (by ring))
  by_contra! fail
  have pos : 0 < d.b := by exact_mod_cast d.length
  have strict : ∑ _ ∈ range d.b, (4*∑ v ∈ Y, w v*h v) <
      ∑ l ∈ range d.b, d.b*p l := by
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr pos.ne')
    intro l hl
    unfold p
    rw [← mul_assoc]
    exact fail l hl
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum] at strict
  exact strict.not_ge (mul_le_mul_of_nonneg_left up d.length.le)

theorem choose_scale (w0 : ∀ v ∈ Y, 0 ≤ w v) (h0 : ∀ v ∈ Y, 0 ≤ h v) (d : Rates) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1/256 ∧ 1 ≤ τ*Real.exp (2*d.b) ∧
      (d.b:ℝ)*(∑ v ∈ Y, if 1/2 < τ*h v then w v else 0) ≤
        4*τ*(∑ v ∈ Y, w v*h v) := by
  obtain ⟨l,hl,ok⟩ := scale_average w0 h0 d
  have a := step_pos l
  refine ⟨1/stepSize l,by positivity,?_,?_,?_⟩
  · exact one_div_le_one_div_of_le (by norm_num)
      (by unfold stepSize; linarith only [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=l)])
  · rw [one_div,one_le_inv_mul₀ a]
    exact scale_cap d (mem_range.mp hl)
  · have eq (v) : 1/2 < 1/stepSize l*h v ↔ stepSize l < 2*h v := by
      rw [div_mul_eq_mul_div,lt_div_iff₀ a]
      constructor <;> intro H <;> linarith
    simp_rw [eq]
    field_simp
    linarith only [ok]

end

end Erdos917.Charge
