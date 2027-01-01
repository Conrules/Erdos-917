import Erdos917.ProfileJointVacancy
import Erdos917.ProfileClippedTotal

/-!
# A clipped loss weighted by the missing pairs in the retained rectangle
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
  {c₁ c₂ c₃ : V → V} {e : V × V} {ρ ξ ℓ γ : ℝ}

theorem clip_on_columns
    (s : Parts G A B C O q θ r)
    (sub : T ⊆ A ×ˢ W) (pos : ∀ w ∈ W, 0 ≤ ϕ w)
    (cap : ∀ e ∈ T, ω e ≤ ϕ e.2)
    (best : ∀ y ∈ W, clipSum G A B U R Z q y ≤ clipSum G A B U R Z q w) :
    (∑ e ∈ T, clipped G A B U R Z q e*ω e) ≤ clipSum G A B U R Z q w*(∑ y ∈ W, ϕ y) := by
  have non (e : V × V) (m : e ∈ A ×ˢ W) : 0 ≤ clipped G A B U R Z q e :=
    s.clipped_nonneg (mem_product.mp m).1 e.2
  have raw : (∑ e ∈ T, clipped G A B U R Z q e*ω e) ≤
      ∑ e ∈ A ×ˢ W, clipped G A B U R Z q e*ϕ e.2 := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun e em _ =>
      mul_nonneg (non e em) (pos _ (mem_product.mp em).2)))
    exact sum_le_sum (fun e em => mul_le_mul_of_nonneg_left (cap e em) (non e (sub em)))
  rw [sum_product,sum_comm] at raw
  rw [Finset.mul_sum]
  refine raw.trans (sum_le_sum ?_)
  intro y ym
  simp only [←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (best y ym) (pos _ ym)

theorem clip_filter (s : Parts G A B C O q θ r) (cols : D ⊆ W)
    (sub : T ⊆ A ×ˢ W) (pos : ∀ w ∈ W, 0 ≤ ϕ w) (cap : ∀ e ∈ T, ω e ≤ ϕ e.2)
    (best : ∀ y ∈ W, clipSum G A B U R Z q y ≤ clipSum G A B U R Z q w) :
    (∑ e ∈ T, (if e.2 ∈ D then clipped G A B U R Z q e else 0)*ω e) ≤
      clipSum G A B U R Z q w*(∑ y ∈ D, ϕ y) := by
  simp only [ite_mul,zero_mul,← sum_filter]
  apply clip_on_columns s _ (fun y ym => pos y (cols ym))
    (fun e m => cap e (mem_filter.mp m).1) (fun y m => best y (cols m))
  intro e m
  obtain ⟨et,ed⟩ := mem_filter.mp m
  exact mem_product.mpr ⟨(mem_product.mp (sub et)).1,ed⟩

theorem clip_thin (s : Parts G A B C O q θ r)
    (sub : T ⊆ A ×ˢ W) (pos : ∀ w ∈ W, 0 ≤ ϕ w) (cap : ∀ e ∈ T, ω e ≤ ϕ e.2)
    (best : ∀ y ∈ W, clipSum G A B U R Z q y ≤ clipSum G A B U R Z q w)
    (bound : ∀ w ∈ W, ϕ w ≤ t) (pt : 0 ≤ t) (enough : Q.card ≤ A.card*q) :
    (∑ e ∈ T, (if e.2 ∈ thinCols G W C (A.card*q) then clipped G A B U R Z q e else 0)*ω e) *
      (A.card*q-Q.card) ≤ clipSum G A B U R Z q w*(t*vacancies G W (C \ Q)) := by
  have cols : thinCols G W C (A.card*q) ⊆ W := filter_subset _ _
  have a := clip_filter s cols sub pos cap best
  have z := sub_nonneg.mpr enough
  have j : (∑ y ∈ thinCols G W C (A.card*q), ϕ y) ≤
      (thinCols G W C (A.card*q)).card*t := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := thinCols G W C (A.card*q))
      (fun y m => bound y (cols m))
  refine (mul_le_mul_of_nonneg_right a z).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (s.clipSum_nonneg w)
  refine (mul_le_mul_of_nonneg_right j z).trans ?_
  rw [mul_comm _ t,mul_assoc]
  exact mul_le_mul_of_nonneg_left (thin_vacancies G W C Q (A.card*q)) pt

end Erdos917.Profile
