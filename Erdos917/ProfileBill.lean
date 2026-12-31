import Mathlib.Algebra.BigOperators.Ring.Finset
import Erdos917.ProfileValue

/-!
# Total cost of a finite combination of moment estimates
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

variable {Y : Type*} [Fintype Y] {ω u : Y → ℝ} {seen : Y → Prop}
  {q β w : ℝ} {f : Frame} {m : Mix}
  {x : ℝ}

theorem inside_center (h : Inside f q β w) :
    (q+β)*(q+β+w) ≤ toMass f.V*(toMass f.V+toMass f.W) :=
  mul_le_mul h.vmax (add_le_add h.vmax h.wmax)
    (add_nonneg (add_nonneg h.q0 h.β0) h.w0) (toMass_nonneg _)

theorem inside_extra (h : Inside f q β w) :
    q*w ≤ toMass f.Q*toMass f.W :=
  mul_le_mul h.qmax h.wmax h.w0 (toMass_nonneg _)

theorem mix_sum (p : Fits q β w ω u seen) (h : Inside f q β w) (hz : m.z ≤ 40) :
    (∑ y, ω y * tested seen (fun i => (m.ray f).value f.d f.k (u i)) y) ≤
      (m.cost f:ℝ) := by
  rcases Nat.eq_zero_or_pos m.z with zero|pos
  · have value (i : Y) : (m.ray f).value f.d f.k (u i) = 0 := by
      have t : 0 ≤ ((400:ℝ)*base*f.W)*u i :=
        mul_nonneg (by positivity) (p.inputs i)
      simp [Ray.value,Mix.ray,zero,t]
    simp [tested,value,Mix.cost,zero]
  let α := (m.z:ℝ)/20
  have low : 1/20 ≤ α := div_le_div_of_nonneg_right
    (by exact_mod_cast pos : (1:ℝ) ≤ m.z) (by norm_num)
  have pc := p.center α low (mix_small hz)
  have pe := p.outside α low (mix_small hz)
  have kc := pc.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (inside_center h) _) (sq_nonneg α))
  have ke := pe.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (inside_extra h) _) (sq_nonneg α))
  have bound := sum_le_sum (s := univ) fun y _ => mix_tested p h hz y
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at bound
  refine bound.trans ?_
  refine (add_le_add
    (mul_le_mul_of_nonneg_left kc (show 0 ≤ (unitCost:ℝ)*m.c by positivity))
    (mul_le_mul_of_nonneg_left ke (show 0 ≤ (unitCost:ℝ)*m.e by positivity))).trans
      (le_of_eq ?_)
  rw [mix_cost]
  unfold α
  ring

theorem bill_sum (p : Fits q β w ω u seen) (h : Inside f q β w) (P : List Mix)
    (hz : ∀ m ∈ P, m.z ≤ 40) :
    (∑ y, ω y * tested seen (fun i => total f.d f.k (P.map (Mix.ray f)) (u i)) y)
      ≤ (f.bill P:ℝ) := by
  induction P with
  | nil => simp [Frame.bill,tested,total]
  | cons m P ih =>
    have left := mix_sum p h (hz m (List.mem_cons_self ..))
    have right := ih (fun t ht => hz t (List.mem_cons_of_mem _ ht))
    rw [Frame.bill,List.map_cons,List.map_cons,List.sum_cons,Nat.cast_add]
    refine le_trans ?_ (add_le_add left right)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro y _
    by_cases hy : seen y <;> simp [tested,hy,total,mul_add]

end Erdos917.Profile
