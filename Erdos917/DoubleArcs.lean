import Erdos917.DoubleBound

/-!
# Optimize the weighted estimate with a single row allocation
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {F : SimpleGraph V} {A : Finset V} {u : V → ℝ}
    {T H s q J : ℝ}

theorem Concentration.Prices.double_scale (a : Concentration.Prices F u A T T)
    {k : ℝ} (hk : 0 ≤ k) :
    Concentration.Prices F (fun x => k*u x) A (k*T) (k*T) := by
  refine ⟨fun x hx => mul_nonneg hk (a.non x hx),?_,?_,a.forbid⟩
  · intro x hx y hy xy
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (a.edge x hx y hy xy) hk
  intro x hx y hy z hz xy xz yz
  rw [← mul_add,← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (a.triple x hx y hy z hz xy xz yz) hk

theorem Concentration.Prices.double_arcs
    (h : Concentration.Prices F u A T T) :
    3*internalArcs F A ≤ 6*(∑ x ∈ A, u x)+2*((A.card : ℝ)-T)^2 := by
  have val := h.double_bound (g:=(A.card:ℝ)) (w := fun _ => 1) (fun _ _ => zero_le_one) (by simp)
  have rowval (x : V) : Concentration.row F A (fun _ => 1) x =
      ((A.filter (F.Adj x)).card : ℝ) := by
    rw [Concentration.row,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp only [Concentration.score,one_mul,rowval,sum_sub_distrib,← mul_sum,
    internal_degree_sum] at val
  linarith only [val]

theorem RowShare.optimize (h : RowShare T H s q)
    (pay : ∀ k : ℝ, 0 ≤ k → 3*J ≤ 6*k*H+2*(s-k*T)^2) :
    2*J ≤ 4*s*min q (2*s/3)-3*(min q (2*s/3))^2 := by
  have size := h.non.trans h.cap
  rcases le_total (2*s/3) q with big|small
  · rw [min_eq_right big]
    linarith only [pay 0 le_rfl]
  rw [min_eq_left small]
  rcases h.full with full|⟨ht,lim⟩
  · have eq : s = 0 := by linarith only [size,small,full]
    rw [full,eq]
    have z := pay 0 le_rfl
    rw [eq] at z
    linarith only [z]
  let k := (s-3*q/2)/T
  have pk : 0 ≤ k := div_nonneg (by linarith only [small]) ht.le
  have kt : k*T = s-3*q/2 := div_mul_cancel₀ _ ht.ne'
  have val := pay k pk
  rw [kt] at val
  have up := mul_le_mul_of_nonneg_left lim pk
  rw [← mul_assoc,kt] at up
  linarith only [val,up]

theorem RowShare.discount (h : RowShare T H s q)
    (pay : ∀ k : ℝ, 0 ≤ k → 3*J ≤ 6*k*H+2*(s-k*T)^2) :
    3*J ≤ 6*s*q-4*q^2 := by
  rcases le_total (2*s/3) q with big|small
  · have size := h.non.trans h.cap
    have prod := mul_nonneg (sub_nonneg.mpr h.cap) (show 0 ≤ 2*q-s by linarith only [size,big])
    linarith only [pay 0 le_rfl,prod]
  have h' := h.optimize pay
  rw [min_eq_left small] at h'
  linarith only [h',sq_nonneg q]

theorem Concentration.Prices.charged (a : Concentration.Prices F u A T T)
    (budget : (∑ x ∈ A, u x) ≤ H) (k : ℝ) (hk : 0 ≤ k) :
    3*internalArcs F A ≤ 6*k*H+2*((A.card : ℝ)-k*T)^2 := by
  have h := (a.double_scale hk).double_arcs
  rw [← mul_sum,← mul_assoc] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left budget (by positivity)) le_rfl)

end Erdos917
