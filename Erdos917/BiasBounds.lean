import Erdos917.BiasScale
import Erdos917.ChargeIndependent

/-!
# Weighted degrees and the potential under the relaxed cutoff
-/

namespace Erdos917.Bias
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

open Draw

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {i : I}
    {X Y U : Finset V} {x y z : V} {w g : V → ℝ} {a q τ : ℝ}
    {p : V → ℝ} {r : V → Prop} {f : V → Bool}

structure Bounds (F : Network V I) (d : Rates) (w : V → ℝ) : Prop extends Light d w where
  own : ∀ x, 0 < w x → ∑ y ∈ F.inside x, w y ≤ 1
  other : ∀ x, 0 < w x → ∑ y ∈ F.far x, w y ≤ d.t

theorem bounds_of_best (h : Best F d a U w) (ha : 0 < a)
    (cap : budget d*(a*Real.exp d.b) ≤ 1) : Bounds F d w :=
  ⟨⟨h.non,fun x => (mul_le_mul_of_nonneg_left (h.bound ha x) (budget_pos d).le).trans cap⟩,
    fun _ => h.own ha,fun _ => h.other ha⟩

theorem Bounds.near_own (h : Bounds F d w) (hx : x ∈ F.part i) (hp : 0 < w x) :
    ∑ y ∈ F.near (F.part i) x, w y ≤ 1 := by
  rw [← in_part.mp hx]
  exact h.own x hp

theorem Bounds.near_away (h : Bounds F d w) (hx : x ∈ F.part i) (hp : 0 < w x) :
    ∑ y ∈ F.near (F.away i) x, w y ≤ d.t := by
  rw [← in_part.mp hx]
  exact h.other x hp

theorem Bounds.seeds (h : Bounds F d w) (hp : 0 < w x) :
    ∑ y ∈ F.seeds x, w y ≤ d.t := by
  apply le_trans _ (h.other x hp)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun y _ _ => h.non y)

theorem initial (h : Best F d a U w) (ha : 0 < a) (cap : budget d*(a*Real.exp d.b) ≤ 1)
    : 7/8*((Fintype.card V:ℝ)*a)-a^2*F.total d ≤ F.score d a U w := by
  have l : a ≤ 1 := by
    apply le_trans _ cap
    have step : a ≤ a*Real.exp d.b :=
      le_mul_of_one_le_right ha.le (Real.one_le_exp d.length.le)
    exact step.trans (le_mul_of_one_le_left (by positivity) (by linarith only [twice d]))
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

theorem mixed_cost (hw : ∀ v, 0 ≤ w v) (cap : ∀ v, w v ≤ q)
    (F : Network V I) (d : Rates) (X Y : Finset V) :
    ∑ x ∈ X, ∑ y ∈ F.near Y x, budget d*F.extra w x y ≤ budget d*q^3*F.exceptions := by
  have old := sum_extra hw cap F d X Y
  simp only [← mul_sum] at old ⊢
  apply le_of_mul_le_mul_left _ d.top
  linarith only [mul_le_mul_of_nonneg_left old (budget_pos d).le]

end

end Erdos917.Bias
