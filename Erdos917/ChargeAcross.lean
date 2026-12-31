import Erdos917.ChargePick
import Erdos917.ChargeExceptions

/-!
# Expected weighted triangles meeting the chosen class in one vertex
-/

namespace Erdos917.Charge
open Finset SimpleGraph
open scoped Classical

noncomputable section

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {i : I}
    {X Y U : Finset V} {x y z : V} {w g : V → ℝ} {a q τ : ℝ}

theorem Control.triple (h : Control F d w) (hx : x ∈ F.part i)
    (hy : y ∈ F.near (F.away i) x) :
    let W := F.near (F.away i) x ∩ F.near (F.away i) y
    avg (probe d w) (fun f =>
      (F.pick d w f x*gate (F.pass d w f) y)*w y*(∑ z ∈ W, w z)) ≤
      w x*w y*(1/d.t)+d.K*F.extra w x y := by
  intro W
  let b := pay d w (F.seeds x) (F.inside y)
  have eq (f) :
      (F.pick d w f x*gate (F.pass d w f) y)*w y*(∑ z ∈ W, w z) =
        w x*w y*((∑ z ∈ W, w z)*b f) := by
    unfold Network.pick gate Network.pass b pay
    split <;> ring
  simp_rw [eq]
  rw [avg_smul,avg_smul]
  unfold Network.extra
  rcases (h.non y).eq_or_lt with e|e
  · simp [← e]
  have non : 0 ≤ avg (probe d w) b := by
    rw [← avg_const (probe d w) 0]
    apply h.legal.mono
    intro f
    unfold b pay
    split
    · exact h.positive _ _
    exact le_rfl
  have main := h.common (h.own y e) (F.seeds x)
  have rest := mul_le_mul_of_nonneg_left ((h.pay_le (F.seeds x) (F.inside y)).trans
    (le_trans (show (1:ℝ) ≤ 2 by norm_num) d.two))
    (sum_nonneg (s:=F.wild x y) (fun z _ => h.non z))
  have up : (∑ z ∈ W, w z)*avg (probe d w) b ≤
      1/d.t+d.K*(∑ z ∈ F.wild x y, w z) := by
    apply (mul_le_mul_of_nonneg_right (count_second h.non hx hy) non).trans
    rw [add_mul]
    exact add_le_add main (rest.trans (mul_comm _ _).le)
  linarith only [mul_le_mul_of_nonneg_left up (mul_nonneg (h.non x) e.le)]

theorem Control.far_total (h : Control F d w) (i : I) :
    ∑ x ∈ F.part i, ∑ y ∈ F.near (F.away i) x, w x*w y*(1/d.t) ≤
      ∑ x ∈ F.part i, w x := by
  apply sum_le_sum
  intro x hx
  rw [← sum_mul,← mul_sum,mul_assoc]
  rcases (h.non x).eq_or_lt with e|e
  · rw [← e,zero_mul]
  apply mul_le_of_le_one_right e.le
  rw [mul_one_div,div_le_one d.pos]
  exact h.near_away hx e

theorem Control.triple_mean (h : Control F d w) (i : I) (cap : ∀ v, w v ≤ q) :
    avg (probe d w) (fun f => F.triples (F.part i) (F.away i) (F.pick d w f)
      w (gate (F.pass d w f))) ≤ (∑ x ∈ F.part i, w x)+d.K*q^3*F.exceptions := by
  apply le_trans _ (add_le_add (h.far_total i) (sum_extra h.non cap F d (F.part i) (F.away i)))
  unfold Network.triples
  simp only [avg_sum,← sum_add_distrib]
  exact sum_le_sum fun _ hx => sum_le_sum fun _ hy => h.triple hx hy

end

end Erdos917.Charge
