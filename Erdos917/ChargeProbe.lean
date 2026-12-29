import Erdos917.ChargeProducts
import Erdos917.ChargeRates

/-!
# A bounded sampling weight with a controlled second moment
-/

namespace Erdos917.Charge
open Finset SimpleGraph
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] {d : Rates} {w : V → ℝ} {S T : Finset V}

structure Bounded (d : Rates) (w : V → ℝ) : Prop where
  non : ∀ v, 0 ≤ w v
  cap : ∀ v, d.K*w v ≤ 1

def probe (d : Rates) (w : V → ℝ) (v : V) : ℝ := d.L*w v

def batch (d : Rates) (w : V → ℝ) (S : Finset V) (f : V → Bool) : ℝ :=
  min d.K (tilt (probe d w) S 1 f)

def ordinary (d : Rates) (w : V → ℝ) (T : Finset V) (f : V → Bool) : Prop :=
  tilt (probe d w) T d.r f ≤ Real.exp (4*d.b)

omit [Fintype V] in
theorem Bounded.half (h : Bounded d w) (v : V) : w v ≤ 1/2 :=
  (d.small_weight (h.non v) (h.cap v)).1

omit [Fintype V] in
theorem Bounded.small (h : Bounded d w) (v : V) : probe d w v ≤ 1/2 :=
  (d.small_weight (h.non v) (h.cap v)).2

omit [Fintype V] in
theorem Bounded.legal (h : Bounded d w) : Legal (probe d w) :=
  fun v => ⟨mul_nonneg d.scale.le (h.non v),(h.small v).trans (by norm_num)⟩

omit [Fintype V] in
theorem Bounded.positive (h : Bounded d w) (S : Finset V) (f : V → Bool) :
    0 ≤ batch d w S f := le_min d.top.le (tilt_pos h.legal S zero_le_one f).le

omit [Fintype V] in
theorem batch_le (d : Rates) (w : V → ℝ) (S : Finset V) (f : V → Bool) :
    batch d w S f ≤ d.K := min_le_left _ _

theorem Bounded.mean_le (h : Bounded d w) (S : Finset V) :
    avg (probe d w) (batch d w S) ≤ 1 :=
  (h.legal.mono (fun f => show batch d w S f ≤ tilt (probe d w) S 1 f from
    min_le_right _ _)).trans (avg_tilt h.legal S zero_le_one).le

theorem Bounded.mean_ge (h : Bounded d w) (mass : ∑ v ∈ S, w v ≤ d.t) :
    1/2 ≤ avg (probe d w) (batch d w S) := by
  let p := probe d w
  let R := tilt p S 1
  let Q := batch d w S
  have loss (f : V → Bool) : d.K*(R f-Q f) ≤ R f*R f := by
    dsimp [Q,batch]
    change d.K*(R f-min d.K (R f)) ≤ R f*R f
    rcases le_total d.K (R f) with le|le
    · rw [min_eq_left le]
      nlinarith [sq_nonneg d.K,mul_le_mul_of_nonneg_right le (d.top.le.trans le)]
    rw [min_eq_right le,sub_self,mul_zero]
    exact mul_self_nonneg _
  have cost := h.legal.mono loss
  rw [avg_smul,avg_sub,show avg p R = 1 from avg_tilt h.legal S zero_le_one] at cost
  have upper : avg p (fun f => R f*R f) ≤ Real.exp (d.L*d.t) := by
    apply (tilt_pair h.legal S S).trans
    rw [inter_self,Real.exp_le_exp]
    unfold probe
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left mass d.scale.le
  apply le_of_mul_le_mul_left _ d.top
  change d.K*(1/2) ≤ d.K * avg p Q
  linarith only [cost,upper,d.large]

omit [Fintype V] in
theorem Rates.linearize (d : Rates) {c : ℝ} (a : 0 ≤ c) (b : c ≤ d.t) :
    Real.exp (d.L*c) ≤ 1+d.K*c := by
  have step := Real.add_one_le_exp (-(d.L*c))
  have mul := mul_le_mul_of_nonneg_left step (Real.exp_pos (d.L*c)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at mul
  have ub := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left b d.scale.le))
      d.scale.le).trans d.curve) a
  linarith only [mul,ub]

theorem Bounded.second (h : Bounded d w) (mass : ∑ v ∈ S, w v ≤ d.t) (T : Finset V) :
    avg (probe d w) (fun f => batch d w S f * batch d w T f) ≤
      1+d.K*∑ v ∈ S ∩ T, w v := by
  have up (f : V → Bool) : batch d w S f * batch d w T f ≤
      tilt (probe d w) S 1 f * tilt (probe d w) T 1 f :=
    mul_le_mul (min_le_right _ _) (min_le_right _ _)
      (h.positive T f) (tilt_pos h.legal S zero_le_one f).le
  apply ((h.legal.mono up).trans (tilt_pair h.legal S T)).trans
  unfold probe
  rw [← mul_sum]
  apply d.linearize (sum_nonneg (fun v _ => h.non v))
  exact (sum_le_sum_of_subset_of_nonneg inter_subset_left (fun v _ _ => h.non v)).trans mass

end

end Erdos917.Charge
