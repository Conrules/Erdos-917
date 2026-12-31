import Erdos917.ChargeOpt

/-!
# Total change of the vertex utility under two opposite variations
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge

open Real

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {x y z : V}
  {S U W : Finset V} {w g : V → ℝ} {a r q : ℝ}

/-- The two weight functions have barycenter w with coefficients 1 and r. -/
def up (w g : V → ℝ) (x : V) : ℝ := w x + g x

def down (r : ℝ) (w g : V → ℝ) (x : V) : ℝ := w x - g x/r

structure Feasible (r : ℝ) (S : Finset V) (w g : V → ℝ) : Prop where
  one : 1 ≤ r
  non : ∀ x, 0 ≤ w x
  cap : ∀ x, (1+r)*w x ≤ 1
  low : ∀ x, -w x ≤ g x
  high : ∀ x, g x ≤ r*w x
  support : ∀ x, x ∉ S → g x = 0

section
omit [Fintype V]

theorem Feasible.pos (h : Feasible r S w g) : 0 < r := zero_lt_one.trans_le h.one

theorem Feasible.up_range (h : Feasible r S w g) (x : V) :
    0 ≤ up w g x ∧ up w g x ≤ (1+r)*w x := by
  unfold up
  constructor <;> linarith only [h.low x,h.high x]

theorem Feasible.down_range (h : Feasible r S w g) (x : V) :
    0 ≤ down r w g x ∧ down r w g x ≤ (1+r)*w x := by
  unfold down
  constructor
  · rw [sub_nonneg,div_le_iff₀ h.pos]
    linarith only [h.high x]
  have a : -w x ≤ g x/r := by
    rw [le_div_iff₀ h.pos]
    linarith only [h.low x,mul_le_mul_of_nonneg_right h.one (h.non x)]
  linarith only [a,mul_le_mul_of_nonneg_right h.one (h.non x)]

theorem Feasible.state_up (h : Feasible r S w g) (s : State F U w) :
    State F U (up w g) := by
  refine ⟨s.free,fun x => (h.up_range x).1,fun x => (h.up_range x).2.trans (h.cap x),?_⟩
  intro x hx
  have p := h.pos
  exact s.room x (pos_of_mul_pos_right (hx.trans_le (h.up_range x).2) (by positivity))

theorem Feasible.state_down (h : Feasible r S w g) (s : State F U w) :
    State F U (down r w g) := by
  refine ⟨s.free,fun x => (h.down_range x).1,fun x => (h.down_range x).2.trans (h.cap x),?_⟩
  intro x hx
  have p := h.pos
  exact s.room x (pos_of_mul_pos_right (hx.trans_le (h.down_range x).2) (by positivity))

theorem utility_scale {u v b : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (cap : v ≤ (1+r)*u) :
    v*(1-log (1+u/a)/b-log (1+r)/b) ≤ utility a b v := by
  have bound : 1+v/a ≤ (1+u/a)*(1+r) := by
    field_simp
    linarith only [cap,mul_pos ha hr]
  have h := log_le_log (by positivity) bound
  rw [log_mul (by positivity) (by positivity)] at h
  unfold utility
  apply mul_le_mul_of_nonneg_left _ hv
  have k := div_le_div_of_nonneg_right h hb.le
  rw [add_div] at k
  linarith only [k]

theorem Feasible.vertex {b : ℝ} (h : Feasible r S w g) (ha : 0 < a) (hb : 0 < b) (x : V) :
    (1+r)*(utility a b (w x)-log (1+r)/b*(if x ∈ S then w x else 0)) ≤
      utility a b (up w g x)+r*utility a b (down r w g x) := by
  by_cases e : x ∈ S
  · have u := utility_scale ha hb h.pos (h.non x) (h.up_range x).1 (h.up_range x).2
    have v := utility_scale ha hb h.pos (h.non x) (h.down_range x).1 (h.down_range x).2
    rw [if_pos e]
    apply le_trans _ (add_le_add u (mul_le_mul_of_nonneg_left v h.pos.le))
    rw [← mul_assoc,← add_mul,show up w g x+r*down r w g x=(1+r)*w x by
      rw [up,down,mul_sub,mul_div_cancel₀ _ h.pos.ne']; ring]
    unfold utility
    exact le_of_eq (by ring)
  simp only [if_neg e,up,down,h.support x e,zero_div,sub_zero,add_zero,mul_zero]
  exact le_of_eq (by ring)

end

theorem Feasible.income {b : ℝ} (h : Feasible r S w g) (ha : 0 < a) (hb : 0 < b) :
    (1+r)*((∑ x, utility a b (w x))-log (1+r)/b*(∑ x ∈ S, w x)) ≤
      (∑ x, utility a b (up w g x))+r*∑ x, utility a b (down r w g x) := by
  have z := sum_le_sum (s:=univ) fun x _ => h.vertex ha hb x
  rw [← mul_sum,sum_sub_distrib,← mul_sum,← sum_filter,sum_add_distrib,← mul_sum] at z
  simpa using z

end

end Erdos917.Variation
