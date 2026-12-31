import Erdos917.ProfileColumnCut

/-!
# Summing the remaining frequent reversals over the target columns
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

def heavyAt (G : SimpleGraph V) (A : Finset V) (F : V → V → V → Fin 5)
    (T : Finset (V × V)) (ω : V × V → ℝ) (η : ℝ)
    (Z : V → Finset V) (v : V) (e : V × V) : Prop :=
  v ∉ Z e.2 ∧ e.1 ∈ heavyRows G A F T ω η v ∩ hits G A e.2

theorem column_mass (G : SimpleGraph V) (A : Finset V) (F : V → V → V → Fin 5)
    (T : Finset (V × V)) (ω : V × V → ℝ) (η : ℝ) (Z : V → Finset V) (v w : V)
    (ϕ : V → ℝ) :
    (∑ x ∈ A, if heavyAt G A F T ω η Z v (x,w) then ϕ w else 0) =
      if v ∉ Z w then columnFrequency G A F T ω η w v * ϕ w else 0 := by
  by_cases h : v ∈ Z w
  · simp [heavyAt,h]
  simp only [heavyAt,h,not_false_eq_true,true_and,if_true]
  have sub : heavyRows G A F T ω η v ∩ hits G A w ⊆ A :=
    inter_subset_right.trans hits_sub
  rw [←sum_filter,show (A.filter fun x => x ∈ heavyRows G A F T ω η v ∩ hits G A w) =
    heavyRows G A F T ω η v ∩ hits G A w by
      ext x
      exact mem_filter.trans ⟨fun m => m.2,fun m => ⟨sub m,m⟩⟩,sum_const,nsmul_eq_mul]
  rfl

theorem Ballots.heavy_cost (b : Ballots G A W R r F T ω δ)
    (pos : ∀ w ∈ W, 0 ≤ ϕ w) (cap : ∀ e ∈ T, ω e ≤ ϕ e.2)
    (η : ℝ) (Z : V → Finset V) (v : V) :
    votes T ω (heavyAt G A F T ω η Z v) ≤
      ∑ w ∈ W, if v ∉ Z w then columnFrequency G A F T ω η w v * ϕ w else 0 := by
  let h := heavyAt G A F T ω η Z v
  have raw : votes T ω h ≤ (∑ e ∈ A ×ˢ W, if h e then ϕ e.2 else 0) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg b.rectangle
      (fun e m _ => ite_nonneg (pos _ (mem_product.mp m).2) le_rfl))
    apply sum_le_sum
    intro e m
    split
    · exact cap _ m
    exact le_rfl
  rw [sum_product,sum_comm] at raw
  exact raw.trans_eq (sum_congr rfl fun w _ => column_mass G A F T ω η Z v w ϕ)

theorem Ballots.cut_cost (b : Ballots G A W R r F T ω δ)
    (pos : ∀ w ∈ W, 0 ≤ ϕ w) (unit : (∑ w ∈ W, ϕ w) ≤ 1)
    (cap : ∀ e ∈ T, ω e ≤ ϕ e.2)
    (cut : ColumnCuts G A U F T ω η l Z) :
    (∑ v ∈ U, votes T ω (heavyAt G A F T ω η Z v)) ≤
      ((U.card:ℝ)+l+1)^2/4 := by
  have raw := sum_le_sum (s := U) (fun v _ => b.heavy_cost pos cap η Z v)
  rw [sum_comm (s := U) (t := W)] at raw
  let M := ((U.card:ℝ)+l+1)^2/4
  have scale : M*(∑ w ∈ W, ϕ w) ≤ M := mul_le_of_le_one_right (by unfold M; positivity) unit
  rw [Finset.mul_sum] at scale
  refine raw.trans ((sum_le_sum ?_).trans scale)
  intro w wm
  rw [←sum_filter,←Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (pos _ wm)
  have eq : U.filter (fun v => v ∉ Z w) = U \ Z w := by
    ext v
    simp
  rw [eq]
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr (by rw [mul_comm]; exact (cut w).quadratic)

end Erdos917.Profile
