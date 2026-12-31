import Erdos917.ProfileContactPlan

/-!
# Capping the loss on exceptional rows at the requested price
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

noncomputable def planCost (l q : ℝ) := min q (l/2)*(l-min q (l/2))

theorem planCost_nonneg (hl : 0 ≤ l) (hq : 0 ≤ q) : 0 ≤ planCost l q :=
  mul_nonneg (le_min hq (by positivity))
    (sub_nonneg.mpr ((min_le_right _ _).trans (by linarith)))

theorem planCost_square (l q : ℝ) : planCost l q ≤ l^2/4 := by
  unfold planCost
  nlinarith only [sq_nonneg (l-2*min q (l/2))]

theorem planCost_bound (hm : 0 ≤ m) (hu : t+m ≤ l) (hq : 0 ≤ q) :
    t*min q m ≤ planCost l q := by
  let z := min q m
  have zp : 0 ≤ z := le_min hq hm
  have zu : t ≤ l-z := by linarith only [hu,show z ≤ m from min_le_right _ _]
  refine (mul_le_mul_of_nonneg_right zu zp).trans ?_
  unfold planCost
  rcases le_total q (l/2) with h|h
  · rw [min_eq_left h]
    have d := mul_nonneg (sub_nonneg.mpr (show z ≤ q from min_le_left _ _))
      (show 0 ≤ l-q-z by linarith only [h,show z ≤ q from min_le_left _ _])
    change (l-z)*z ≤ q*(l-q)
    linarith only [d]
  · rw [min_eq_right h]
    change (l-z)*z ≤ l/2*(l-l/2)
    nlinarith only [sq_nonneg (l-2*z)]

theorem ContactPlan.single (c : ContactPlan G A U R Z) (w : V) (ν : ℕ) :
    (∑ x ∈ A, (min ν (discount G A U R Z (x,w)) : ℝ)) ≤ planCost U.card ν := by
  simp only [discount]
  have eq : (A.filter fun x => x ∈ Z w) = Z w := by
    ext x
    exact mem_filter.trans ⟨fun m => m.2,fun m => ⟨(c w).inside m,m⟩⟩
  have cv (x : V) : min (ν:ℝ) (if x ∈ Z w then (surplus G A U R Z w:ℝ) else 0) =
      if x ∈ Z w then min (ν:ℝ) (surplus G A U R Z w:ℝ) else 0 := by
    by_cases h : x ∈ Z w <;> simp [h]
  simp only [Nat.cast_ite,Nat.cast_zero,cv]
  rw [←sum_filter,eq,sum_const,nsmul_eq_mul]
  exact planCost_bound (by positivity) (by exact_mod_cast c.cap w) (by positivity)

theorem ContactPlan.total (c : ContactPlan G A U R Z)
    (sub : T ⊆ A ×ˢ W) (pos : ∀ w ∈ W, 0 ≤ ϕ w) (unit : (∑ w ∈ W, ϕ w) ≤ 1)
    (cap : ∀ e ∈ T, ω e ≤ ϕ e.2) (ν : ℕ) :
    (∑ e ∈ T, (min ν (discount G A U R Z e):ℝ)*ω e) ≤ planCost U.card ν := by
  have raw : (∑ e ∈ T, (min ν (discount G A U R Z e):ℝ)*ω e) ≤
      ∑ e ∈ A ×ˢ W, (min ν (discount G A U R Z e):ℝ)*ϕ e.2 := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun e em _ =>
      mul_nonneg (by positivity) (pos _ (mem_product.mp em).2)))
    exact sum_le_sum (fun e em => mul_le_mul_of_nonneg_left (cap e em) (by positivity))
  rw [sum_product,sum_comm] at raw
  have scale : planCost U.card ν*(∑ w ∈ W, ϕ w) ≤ planCost U.card ν :=
    mul_le_of_le_one_right (planCost_nonneg (by positivity) (by positivity)) unit
  rw [Finset.mul_sum] at scale
  refine raw.trans ((sum_le_sum ?_).trans scale)
  intro w wm
  simp only [←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (c.single w ν) (pos _ wm)

end Erdos917.Profile
