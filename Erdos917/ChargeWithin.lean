import Erdos917.ChargePick
import Erdos917.ChargeExceptions

/-!
# Expected weight of adjacent pairs from the chosen class
-/

namespace Erdos917.Charge
open Finset SimpleGraph
open scoped Classical

noncomputable section

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {i : I}
    {X Y U : Finset V} {x y z : V} {w g : V → ℝ} {a q τ : ℝ}

theorem Control.pair (h : Control F d w) (hx : x ∈ F.part i)
    (hy : y ∈ F.near (F.part i) x) :
    avg (probe d w) (fun f => F.pick d w f x * F.pick d w f y) ≤
      w x*w y+d.K*F.extra w x y := by
  have eq (f) : F.pick d w f x * F.pick d w f y =
      (w x*w y)*(batch d w (F.seeds x) f * batch d w (F.seeds y) f) := by
    unfold Network.pick
    ring
  simp_rw [eq]
  rw [avg_smul]
  rcases (h.non x).eq_or_lt with e|e
  · unfold Network.extra
    rw [← e]
    simp
  have up := (h.second (h.seeds e) (F.seeds y)).trans
    (add_le_add (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_left (count_first h.non hx hy) d.top.le))
  unfold Network.extra
  linarith only [mul_le_mul_of_nonneg_left up (mul_nonneg e.le (h.non y))]

theorem Control.pair_total (h : Control F d w) (i : I) :
    F.pairs (F.part i) w ≤ ∑ x ∈ F.part i, w x := by
  rw [pairs_eq]
  apply sum_le_sum
  intro x hx
  rcases (h.non x).eq_or_lt with e|e
  · rw [← e,zero_mul]
  exact mul_le_of_le_one_right e.le (h.near_own hx e)

theorem Control.pair_mean (h : Control F d w) (i : I) (cap : ∀ v, w v ≤ q) :
    avg (probe d w) (fun f => F.pairs (F.part i) (F.pick d w f)) ≤
      (∑ x ∈ F.part i, w x) + d.K*q^3*F.exceptions := by
  apply le_trans _ (add_le_add (h.pair_total i) (sum_extra h.non cap F d (F.part i) (F.part i)))
  unfold Network.pairs
  simp only [avg_sum,← sum_add_distrib]
  exact sum_le_sum fun _ hx => sum_le_sum fun _ hy => h.pair hx hy

end

end Erdos917.Charge
