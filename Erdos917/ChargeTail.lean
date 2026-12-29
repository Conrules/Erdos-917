import Erdos917.ChargeProbe

/-!
# Suppressing a large overlap while discarding little weight
-/

namespace Erdos917.Charge
open Finset SimpleGraph
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] {d : Rates} {w : V → ℝ} {S T : Finset V}

theorem Bounded.discard (h : Bounded d w) (T : Finset V) :
    avg (probe d w) (fun f => if ordinary d w T f then 0 else 1) ≤
      Real.exp (-(4*d.b)) := by
  let p := probe d w
  let V' := tilt p T d.r
  have point (f : V → Bool) :
      Real.exp (4*d.b)*(if ordinary d w T f then (0:ℝ) else 1) ≤ V' f := by
    unfold ordinary
    split
    · rw [mul_zero]; exact (tilt_pos h.legal T d.small f).le
    rw [mul_one]
    exact (lt_of_not_ge (by assumption)).le
  have b := h.legal.mono point
  rw [avg_smul,show avg p V' = 1 from avg_tilt h.legal T d.small] at b
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact b

def pay (d : Rates) (w : V → ℝ) (S T : Finset V) (f : V → Bool) : ℝ :=
  if ordinary d w T f then batch d w S f else 0

theorem Bounded.pay_le (h : Bounded d w) (S T : Finset V) :
    avg (probe d w) (pay d w S T) ≤ 1 := by
  apply le_trans _ (h.mean_le S)
  apply h.legal.mono
  intro f
  unfold pay
  split
  · exact le_rfl
  exact h.positive S f

theorem Bounded.saved (h : Bounded d w) (mass : ∑ v ∈ T, w v ≤ 1)
    (large : 1/d.t ≤ ∑ v ∈ S ∩ T, w v) :
    avg (probe d w) (pay d w S T) ≤ Real.exp (-d.t) := by
  let p := probe d w
  have point (f : V → Bool) : pay d w S T f ≤
      Real.exp (4*d.b)*(tilt p S 1 f / tilt p T d.r f) := by
    have s := tilt_pos h.legal S (show (0:ℝ) ≤ 1 by norm_num) f
    have t := tilt_pos h.legal T d.small f
    rw [← mul_div_assoc]
    apply (le_div_iff₀ t).mpr
    unfold pay
    split
    · rw [mul_comm (Real.exp _)]
      exact mul_le_mul (min_le_right _ _) (by assumption) t.le s.le
    rw [zero_mul]
    exact mul_nonneg (Real.exp_pos _).le s.le
  apply (h.legal.mono point).trans
  rw [avg_smul]
  apply (mul_le_mul_of_nonneg_left (tilt_inverse h.legal h.small d.small d.limit S T)
    (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_exp]
  unfold probe
  rw [← mul_sum,← mul_sum]
  have hi := mul_le_mul_of_nonneg_left mass (mul_nonneg (sq_nonneg d.r) d.scale.le)
  have lo := mul_le_mul_of_nonneg_left large (mul_nonneg d.small d.scale.le)
  have eq : d.r*d.L/(4*d.t) = d.r*d.L*(1/d.t)/4 := by ring
  have gap := d.gap
  rw [eq] at gap
  linarith only [hi,lo,gap]

theorem Bounded.common (h : Bounded d w) (mass : ∑ v ∈ T, w v ≤ 1) (S : Finset V) :
    (∑ v ∈ S ∩ T, w v) * avg (probe d w) (pay d w S T) ≤ 1/d.t := by
  have pos := sum_nonneg (s := S ∩ T) (fun v _ => h.non v)
  rcases le_total (∑ v ∈ S ∩ T, w v) (1/d.t) with lt|ge
  · exact (mul_le_of_le_one_right pos (h.pay_le S T)).trans lt
  have cap := (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun v _ _ => h.non v)
    (s := S ∩ T)).trans mass
  exact (mul_le_mul_of_nonneg_left (h.saved mass ge) pos).trans
    ((mul_le_of_le_one_left (Real.exp_pos _).le cap).trans
      ((le_div_iff₀ d.pos).mpr (by rw [mul_comm]; exact d.inverse)))

end

end Erdos917.Charge
