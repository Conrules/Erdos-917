import Erdos917.VariationLower
import Erdos917.VariationUpper
import Erdos917.ChargeChoice

/-!
# An independent set estimate from two deterministic variations of the potential
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {x y z : V}
  {S U W : Finset V} {w g : V → ℝ} {a r q : ℝ}

theorem initial (h : Best F d a U w) (ha : 0 < a) (cap : 2*d.t*(a*Real.exp d.b) ≤ 1)
    : 7/8*((Fintype.card V:ℝ)*a)-a^2*F.total d ≤ F.score d a U w := by
  have l : a ≤ 1 := by
    apply le_trans _ cap
    have step : a ≤ a*Real.exp d.b :=
      le_mul_of_one_le_right ha.le (Real.one_le_exp d.length.le)
    exact step.trans (le_mul_of_one_le_left (by positivity) (by linarith only [d.size]))
  have s : State F ∅ (fun _ => a) :=
    ⟨by simp [Network.free],fun _ => ha.le,fun _ => l,by simp [Network.room]⟩
  have eq : F.penalty d (fun _ => a) = a^2*F.total d := by
    unfold Network.penalty Network.total
    simp only [mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have up := mul_le_mul_of_nonneg_left (utility_start ha (show 100 ≤ (d.b:ℝ) by
    linarith only [d.size,d.wide])) (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))
  apply le_trans _ (h.top _ _ s)
  unfold Network.score
  rw [eq,card_empty,Nat.cast_zero,sum_const,card_univ,nsmul_eq_mul]
  linarith only [up]

theorem residual (s : Best F d a U w) (ha : 0 < a)
    (size : d.t*(1+d.t)*Real.log (1+d.t) ≤ d.b)
    (cap : 2*d.t*(a*Real.exp d.b) ≤ 1) :
    43*(∑ x, w x) ≤ d.t*(2*d.t*(a*Real.exp d.b)^3*F.exceptions) := by
  have lim (x : V) : (1+d.t)*w x ≤ 1 := by
    have u := mul_le_mul_of_nonneg_left (s.bound ha x)
      (show 0 ≤ 2*d.t by have := d.pos; positivity)
    linarith only [cap,u,mul_le_mul_of_nonneg_right d.size (s.non x)]
  have lo (x : V) : 2*w x ≤ 1 := by
    linarith only [lim x,mul_le_mul_of_nonneg_right d.size (s.non x)]
  have b := mixed_upper F s.non (s.bound ha)
  have e := total_nn F.mixed s.non
  linarith only [lower s ha lo,upper s ha lim size,
    mul_le_mul_of_nonneg_right (one_le_pow₀ d.size (n:=2)) e,
    mul_le_mul_of_nonneg_left b (sq_nonneg d.t)]

/-- The parameter t is a price parameter and need not equal the number of classes. -/
theorem independent (F : Network V I) (d : Rates)
    (size : d.t*(1+d.t)*Real.log (1+d.t) ≤ d.b)
    (ha : 0 < a) (cap : 2*d.t*(a*Real.exp d.b) ≤ 1) :
    ∃ U, F.free U ∧ 7/8*((Fintype.card V:ℝ)*a) ≤
      100*(U.card:ℝ)+a^2*F.total d+(d.t*(2*d.t*(a*Real.exp d.b)^3*F.exceptions))/43 := by
  obtain ⟨U,w,s⟩ := best_exists F d ha
  have heavy := residual s ha size cap
  have lower := initial s ha cap
  have un := sum_le_sum (s:=univ) (fun x _ => utility_upper ha d.length (s.non x))
  have cost : 0 ≤ F.penalty d w := sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (cost_range _ _ _ _).1 (mul_nonneg (s.non x) (s.non y))
  refine ⟨U,s.free,?_⟩
  unfold Network.score at lower
  linarith only [heavy,lower,un,cost]

theorem independent_large (F : Network V I) (d : Rates)
    (size : d.t*(1+d.t)*Real.log (1+d.t) ≤ d.b)
    (ha : 0 < a) (cap : 2*d.t*(a*Real.exp d.b) ≤ 1)
    (fees : a^2*F.total d ≤ (Fintype.card V:ℝ)*a/8)
    (rare : d.t*(2*d.t*(a*Real.exp d.b)^3*F.exceptions) ≤ (Fintype.card V:ℝ)*a) :
    ∃ U, F.free U ∧ (Fintype.card V:ℝ)*a ≤ 140*(U.card:ℝ) := by
  obtain ⟨U,u,h⟩ := independent F d size ha cap
  refine ⟨U,u,?_⟩
  linarith only [fees,rare,h,Nat.cast_nonneg (α:=ℝ) U.card]

end

end Erdos917.Variation
