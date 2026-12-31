import Erdos917.VariationMix

/-!
# The quadratic penalty under opposite variations of vertex weights
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

open Real

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {x y z : V}
  {S U W : Finset V} {w g : V → ℝ} {a r q : ℝ}

theorem pair_identity {u v c e b : ℝ} (hr : 0 < r) :
    r*(b*((u+c)*(v+e))) + r^2*(b*((u-c/r)*(v-e/r))) =
    (r+r^2)*(b*(u*v))+(1+r)*(b*(c*e)) := by
  field_simp
  ring

theorem quadratic (F : Network V I) (d : Rates) (hr : 0 < r) (w g : V → ℝ) :
    r*F.penalty d (up w g)+r^2*F.penalty d (down r w g) =
      (r+r^2)*F.penalty d w+(1+r)*F.penalty d g := by
  simp only [Network.penalty,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => pair_identity hr

theorem compare (h : Feasible r S w g) (s : Best F d a U w) (ha : 0 < a)
    (first : State F W (up w g)) :
    100*r*((W.card:ℝ)-U.card) ≤ (1+r)*
      (r*(log (1+r)/d.b*(∑ x ∈ S, w x))+F.penalty d g) := by
  have one := mul_le_mul_of_nonneg_left (s.top _ _ first) h.pos.le
  have two := mul_le_mul_of_nonneg_left (s.top _ _ (h.state_down s.toState)) (sq_nonneg r)
  have gain := mul_le_mul_of_nonneg_left (h.income ha d.length) h.pos.le
  unfold Network.score at one two
  linarith only [one,two,gain,quadratic F d h.pos w g]

theorem curvature (h : Feasible r S w g) (s : Best F d a U w) (ha : 0 < a) :
    0 ≤ r*(log (1+r)/d.b*(∑ x ∈ S, w x))+F.penalty d g := by
  have u := compare h s ha (h.state_up s.toState)
  rw [sub_self,mul_zero] at u
  have := h.pos
  exact nonneg_of_mul_nonneg_right u (by positivity)

end

end Erdos917.Variation
