import Erdos917.BiasDraw

/-!
# Expected costs of pairs and triangles under the sparse marking rule
-/

namespace Erdos917.Bias
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {i : I}
    {X Y U : Finset V} {x y z : V} {w g : V → ℝ} {a q τ : ℝ}
    {p : V → ℝ} {r : V → Prop} {f : V → Bool}

theorem Bounds.pair (h : Bounds F d w) (hx : x ∈ F.part i)
    (hy : y ∈ F.near (F.part i) x) :
    avg (prior d w) (fun f => select F d w f x * select F d w f y) ≤
      w x*w y+budget d*F.extra w x y := by
  have eq (f) : select F d w f x * select F d w f y =
      (w x*w y)*(capped d w (F.seeds x) f * capped d w (F.seeds y) f) := by
    unfold select
    ring
  simp_rw [eq]
  rw [avg_smul]
  rcases (h.non x).eq_or_lt with e|e
  · unfold Network.extra
    rw [← e]
    simp
  have up := (h.second (F.seeds x) (F.seeds y)).trans
    (add_le_add (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_left (count_first h.non hx hy) (budget_pos d).le))
  unfold Network.extra
  linarith only [mul_le_mul_of_nonneg_left up (mul_nonneg e.le (h.non y))]

theorem Bounds.pair_total (h : Bounds F d w) (i : I) :
    F.pairs (F.part i) w ≤ ∑ x ∈ F.part i, w x := by
  rw [pairs_eq]
  apply sum_le_sum
  intro x hx
  rcases (h.non x).eq_or_lt with e|e
  · rw [← e,zero_mul]
  exact mul_le_of_le_one_right e.le (h.near_own hx e)

theorem Bounds.pair_mean (h : Bounds F d w) (i : I) (cap : ∀ v, w v ≤ q) :
    avg (prior d w) (fun f => F.pairs (F.part i) (select F d w f)) ≤
      (∑ x ∈ F.part i, w x) + budget d*q^3*F.exceptions := by
  apply le_trans _ (add_le_add (h.pair_total i) (mixed_cost h.non cap F d (F.part i) (F.part i)))
  unfold Network.pairs
  simp only [avg_sum,← sum_add_distrib]
  exact sum_le_sum fun _ hx => sum_le_sum fun _ hy => h.pair hx hy

theorem Bounds.triple (h : Bounds F d w) (hx : x ∈ F.part i)
    (hy : y ∈ F.near (F.away i) x) :
    let W := F.near (F.away i) x ∩ F.near (F.away i) y
    avg (prior d w) (fun f =>
      (select F d w f x*gate (clearAt F f) y)*w y*(∑ z ∈ W, w z)) ≤
      w x*w y*(1/d.t)+budget d*F.extra w x y := by
  intro W
  let b := pay d w (F.seeds x) (F.inside y)
  have eq (f) :
      (select F d w f x*gate (clearAt F f) y)*w y*(∑ z ∈ W, w z) =
        w x*w y*((∑ z ∈ W, w z)*b f) := by
    unfold select gate clearAt b pay
    split <;> ring
  simp_rw [eq]
  rw [avg_smul,avg_smul]
  unfold Network.extra
  rcases (h.non y).eq_or_lt with e|e
  · simp [← e]
  have non : 0 ≤ avg (prior d w) b := by
    rw [← avg_const (prior d w) 0]
    apply h.legal.mono
    intro f
    unfold b pay
    split
    · exact h.capped_nn _ _
    exact le_rfl
  have main := h.common (F.seeds x) (F.inside y)
  have rest := mul_le_mul_of_nonneg_left ((h.pay_le (F.seeds x) (F.inside y)).trans
    (le_trans (show (1:ℝ) ≤ 2 by norm_num) (twice d)))
    (sum_nonneg (s:=F.wild x y) (fun z _ => h.non z))
  have up : (∑ z ∈ W, w z)*avg (prior d w) b ≤
      1/d.t+budget d*(∑ z ∈ F.wild x y, w z) := by
    apply (mul_le_mul_of_nonneg_right (count_second h.non hx hy) non).trans
    rw [add_mul]
    exact add_le_add main (rest.trans (mul_comm _ _).le)
  linarith only [mul_le_mul_of_nonneg_left up (mul_nonneg (h.non x) e.le)]

theorem Bounds.far_total (h : Bounds F d w) (i : I) :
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

theorem Bounds.triple_mean (h : Bounds F d w) (i : I) (cap : ∀ v, w v ≤ q) :
    avg (prior d w) (fun f => F.triples (F.part i) (F.away i) (select F d w f)
      w (gate (clearAt F f))) ≤ (∑ x ∈ F.part i, w x)+budget d*q^3*F.exceptions := by
  apply le_trans _ (add_le_add (h.far_total i) (mixed_cost h.non cap F d (F.part i) (F.away i)))
  unfold Network.triples
  simp only [avg_sum,← sum_add_distrib]
  exact sum_le_sum fun _ hx => sum_le_sum fun _ hy => h.triple hx hy

end

end Erdos917.Bias
