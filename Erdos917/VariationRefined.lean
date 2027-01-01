import Erdos917.VariationLedger
import Erdos917.VariationIndependent

/-!
# A smaller sufficient utility parameter for independent sets
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge Real

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {x y z : V}
  {S U W X Y : Finset V} {w g : V → ℝ} {a b r q : ℝ}

theorem refined_mass (s : Best F d a U w) (ha : 0 < a)
    (scale : d.t^2*log (1+d.t) ≤ 40*d.b)
    (cap : 2*d.t*(a*exp d.b) ≤ 1) :
    16*(∑ x, w x) ≤ d.t^2*((a*exp d.b)^3*F.exceptions) := by
  have p := d.pos
  have hc (x : V) : (1+d.t)*w x ≤ 1 := by
    have v := mul_le_mul_of_nonneg_left (s.bound ha x) (show 0 ≤ 2*d.t by positivity)
    linarith only [v,cap,mul_le_mul_of_nonneg_right d.size (s.non x)]
  have u := weighted_obstruction s ha d.size hc scale
  have e := mul_le_mul_of_nonneg_left (internal_cap s ha) p.le
  have n := total_nn F.mixed s.non
  have k := mul_le_mul_of_nonneg_right (one_le_pow₀ d.size (n:=2)) n
  have z : 16*(∑ x, w x) ≤ d.t^2*total F.mixed w := by
    apply le_of_mul_le_mul_left _ p
    linarith only [u,e,mul_le_mul_of_nonneg_left k p.le]
  exact z.trans (mul_le_mul_of_nonneg_left (mixed_upper F s.non (s.bound ha)) (sq_nonneg d.t))

theorem refined_start (s : Best F d a U w) (ha : 0 < a)
    (cap : 2*d.t*(a*exp d.b) ≤ 1)
    (fees : a^2*F.total d ≤ (Fintype.card V:ℝ)*a/8) :
    3/4*((Fintype.card V:ℝ)*a) ≤ 100*(U.card:ℝ)+∑ x, w x := by
  have h := initial s ha cap
  have n := sum_le_sum (s:=univ) (fun x _ => utility_upper ha d.length (s.non x))
  have c : 0 ≤ F.penalty d w := sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (cost_range _ _ _ _).1 (mul_nonneg (s.non x) (s.non y))
  unfold Network.score at h
  linarith only [h,n,c,fees]

theorem refined_large (F : Network V I) (d : Rates)
    (scale : d.t^2*log (1+d.t) ≤ 40*d.b)
    (ha : 0 < a) (cap : 2*d.t*(a*exp d.b) ≤ 1)
    (fees : a^2*F.total d ≤ (Fintype.card V:ℝ)*a/8)
    (rare : d.t*(2*d.t*(a*exp d.b)^3*F.exceptions) ≤ (Fintype.card V:ℝ)*a) :
    ∃ U, F.free U ∧ (Fintype.card V:ℝ)*a ≤ 140*(U.card:ℝ) := by
  obtain ⟨U,w,s⟩ := best_exists F d ha
  refine ⟨U,s.free,?_⟩
  linarith only [refined_start s ha cap fees,refined_mass s ha scale cap,rare,
    Nat.cast_nonneg (α:=ℝ) U.card]

end

end Erdos917.Variation
