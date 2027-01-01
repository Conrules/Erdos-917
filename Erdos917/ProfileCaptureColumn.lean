import Erdos917.ProfileClippedTransfer
import Erdos917.ProfileCaptureVariance

/-!
# A contact plan supplies the set used in the variance estimate
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d α μ : ℕ} {q θ β δ E τ η : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}
  {Ω : ℝ} {κ ν : ℕ}
  {D H X₁ Y₁ : Finset V} {i j : Fin 5} {M m l t g : ℝ}
  {T : Finset (V × V)} {K : Finset V} {ω : V × V → ℝ} {ϕ : V → ℝ}
  {Z : V → Finset V} {L₀ : V → Prop}
  {J D₁ D₂ : Finset V} {d₀ : V → ℕ}

noncomputable def normalizedMiss (G : SimpleGraph V) (A B : Finset V)
    (q : ℝ) (x : V) : ℝ :=
  ((B.card:ℝ)-(hits G B x).card)/(A.card*q)

theorem Parts.normalized_range (s : Parts G A B C O q θ r) (ax : x ∈ A) :
    0 ≤ normalizedMiss G A B q x ∧ normalizedMiss G A B q x ≤ 1 := by
  have e := s.rowGap_pos ax
  have h := mul_pos s.pos s.q0
  unfold normalizedMiss
  unfold rowGap at e
  exact ⟨div_nonneg (sub_nonneg.mpr (hits_le G B x)) h.le,
    (div_le_one h).mpr (by linarith only [e])⟩

theorem missed_sum (G : SimpleGraph V) (A B J : Finset V) (q : ℝ) :
    ∑ x ∈ J, (1/(A.card:ℝ))*normalizedMiss G A B q x =
      vacancies G J B / (A.card*(A.card*q)) := by
  simp only [normalizedMiss,←mul_sum,←sum_div,vacancies_hits]
  ring

theorem ContactPlan.capture (c : ContactPlan G A U R Z)
    (s : Parts G A B C O q θ r) (w : V)
    (size : ((Z w).card:ℝ)/A.card ≤ t)
    (large : l ≤ clipSum G A B U R Z q w / (A.card*(A.card*q))) :
    Capture A (fun _ => 1/(A.card:ℝ)) (normalizedMiss G A B q)
      (fun x => if x ∈ Z w then 1 else 0)
      (vacancies G A B / (A.card*(A.card*q))) t l := by
  have p := s.pos
  have qpos := mul_pos p s.q0
  have sub := (c w).inside
  have eq : (A.filter fun x => x ∈ Z w) = Z w := by
    ext x
    simp only [mem_filter]
    exact ⟨And.right,fun hx => ⟨sub hx,hx⟩⟩
  refine ⟨fun _ _ => by positivity,?_,missed_sum G A B A q,?_,?_,?_,?_⟩
  · rw [sum_const,nsmul_eq_mul]
    field_simp
  · intro x _
    split <;> norm_num
  · intro x _
    split <;> norm_num
  · simp only [mul_ite,mul_one,mul_zero,←sum_filter,eq,sum_const,nsmul_eq_mul]
    simpa only [mul_one_div] using size
  · simp only [mul_ite,mul_one,mul_zero,ite_mul,zero_mul,←sum_filter,eq,mul_sub,
      sum_sub_distrib,missed_sum,sum_const,nsmul_eq_mul]
    apply large.trans
    have a := c.clip_budget s w
    have h : 0 < (A.card:ℝ)*(A.card*q) := mul_pos p qpos
    apply le_of_mul_le_mul_right _ h
    rw [div_mul_cancel₀ _ h.ne',sub_mul,div_mul_cancel₀ _ h.ne']
    rw [show ((Z w).card:ℝ)*(1/A.card)*(A.card*(A.card*q)) =
        (Z w).card*(A.card*q) by field_simp]
    linarith only [a]

end Erdos917.Profile
