import Erdos917.ChargeOpt

/-!
# A heaviest class at a maximum of the weighted objective
-/

namespace Erdos917.Charge
open Finset SimpleGraph
open scoped Classical

noncomputable section

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {i : I}
    {X Y U : Finset V} {x y z : V} {w g : V → ℝ} {a q τ : ℝ}

structure Control (F : Network V I) (d : Rates) (w : V → ℝ) : Prop extends Bounded d w where
  own : ∀ x, 0 < w x → ∑ y ∈ F.inside x, w y ≤ 1
  other : ∀ x, 0 < w x → ∑ y ∈ F.far x, w y ≤ d.t

theorem Best.control (h : Best F d a U w) (ha : 0 < a) (cap : d.K*(a*Real.exp d.b) ≤ 1) :
    Control F d w :=
  ⟨h.bounded ha cap,fun _ => h.own ha,fun _ => h.other ha⟩

theorem Control.near_own (h : Control F d w) (hx : x ∈ F.part i) (hp : 0 < w x) :
    ∑ y ∈ F.near (F.part i) x, w y ≤ 1 := by
  rw [← in_part.mp hx]
  exact h.own x hp

theorem Control.near_away (h : Control F d w) (hx : x ∈ F.part i) (hp : 0 < w x) :
    ∑ y ∈ F.near (F.away i) x, w y ≤ d.t := by
  rw [← in_part.mp hx]
  exact h.other x hp

theorem Control.seeds (h : Control F d w) (hp : 0 < w x) :
    ∑ y ∈ F.seeds x, w y ≤ d.t := by
  apply le_trans _ (h.other x hp)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun y _ _ => h.non y)

def Network.total (F : Network V I) (d : Rates) : ℝ := ∑ x, ∑ y, F.unitCost d x y

theorem Best.initial (h : Best F d a U w) (ha : 0 < a) (cap : d.K*(a*Real.exp d.b) ≤ 1)
    : 7/8*((Fintype.card V:ℝ)*a)-a^2*F.total d ≤ F.score d a U w := by
  have l : a ≤ 1 := by
    apply le_trans _ cap
    have step : a ≤ a*Real.exp d.b :=
      le_mul_of_one_le_right ha.le (Real.one_le_exp d.length.le)
    exact step.trans (le_mul_of_one_le_left (by positivity) (by linarith only [d.two]))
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

variable [Fintype I]

theorem heaviest (F : Network V I) (d : Rates) (eq : (Fintype.card I:ℝ) = d.t) (w : V → ℝ) :
    ∃ i : I, ∑ x, w x ≤ d.t * ∑ x ∈ F.part i, w x := by
  have pos : 0 < Fintype.card I := by exact_mod_cast (eq.symm ▸ d.pos : 0 < (Fintype.card I:ℝ))
  have ne := Fintype.card_pos_iff.mp pos
  obtain ⟨i,_,hi⟩ := exists_max_image (univ : Finset I)
    (fun i => ∑ x ∈ F.part i, w x) univ_nonempty
  refine ⟨i,?_⟩
  have key : ∑ i, ∑ x ∈ F.part i, w x = ∑ x, w x := by
    simp only [Network.part,sum_filter]
    rw [sum_comm]
    simp
  rw [← key,← eq,← card_univ,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum hi

end

end Erdos917.Charge
