import Erdos917.BiasTotal

/-!
# An independent set theorem with cubic growth of the logarithmic cutoff
-/

namespace Erdos917.Bias
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {i : I}
    {X Y U : Finset V} {x y z : V} {w g : V → ℝ} {a q τ : ℝ}
    {p : V → ℝ} {r : V → Prop} {f : V → Bool}

theorem heavy (s : Best F d a U w) (ha : 0 < a) (c : Bounds F d w)
    (cap : ∀ v, w v ≤ q) (i : I) (chosen : ∑ x, w x ≤ d.t*∑ x ∈ F.part i, w x) :
    8*(∑ x ∈ F.part i, w x) ≤ budget d*q^3*F.exceptions := by
  let X := F.part i
  let Y := F.away i
  have point (f : V → Bool) := test s c (c.trial f) ha i (clearAt F f)
  dsimp only at point
  have av := c.legal.mono point
  rw [avg_smul,avg_add,avg_add,avg_smul,avg_smul] at av
  have non := sum_nonneg (s:=X) (fun x _ => c.non x)
  have sub : ∑ x ∈ Y, w x ≤ d.t*∑ x ∈ X, w x :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ Y) (fun x _ _ => c.non x)).trans chosen
  have pi := c.paid Y non sub
  have lower := c.lower X
  have a₁ := c.pair_mean i cap
  have a₂ := c.triple_mean i cap
  unfold X Y at pi
  unfold X at lower non
  linarith only [av,lower,pi,a₁,a₂,non]

/-- The error from triangles is additive. Triangles of a single charge are unrestricted. -/
theorem independent [Fintype I] (F : Network V I) (d : Rates) (eq : (Fintype.card I:ℝ) = d.t)
    (ha : 0 < a) (cap : budget d*(a*Real.exp d.b) ≤ 1) :
    ∃ U, F.free U ∧ 7/8*((Fintype.card V:ℝ)*a) ≤
      100*(U.card:ℝ)+a^2*F.total d+d.t/8*(budget d*(a*Real.exp d.b)^3*F.exceptions) := by
  obtain ⟨U,w,s⟩ := best_exists F d ha
  obtain ⟨i,big⟩ := heaviest F d eq w
  have heavy := heavy s ha (bounds_of_best s ha cap) (s.bound ha) i big
  have lower := initial s ha cap
  have un := sum_le_sum (s:=univ) (fun x _ => utility_upper ha d.length (s.non x))
  have cost : 0 ≤ F.penalty d w := sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (cost_range _ _ _ _).1 (mul_nonneg (s.non x) (s.non y))
  refine ⟨U,s.free,?_⟩
  unfold Network.score at lower
  linarith only [big,lower,un,cost,mul_le_mul_of_nonneg_left heavy d.pos.le]

theorem independent_large [Fintype I] (F : Network V I) (d : Rates)
    (eq : (Fintype.card I:ℝ) = d.t) (ha : 0 < a) (cap : budget d*(a*Real.exp d.b) ≤ 1)
    (fees : a^2*F.total d ≤ (Fintype.card V:ℝ)*a/8)
    (rare : d.t*(budget d*(a*Real.exp d.b)^3*F.exceptions) ≤ (Fintype.card V:ℝ)*a) :
    ∃ U, F.free U ∧ (Fintype.card V:ℝ)*a ≤ 160*(U.card:ℝ) := by
  obtain ⟨U,u,h⟩ := independent F d eq ha cap
  exact ⟨U,u,by linarith only [fees,rare,h]⟩

end

end Erdos917.Bias
