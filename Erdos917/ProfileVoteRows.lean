import Erdos917.ProfileBallots

/-!
# Normalizing a weight that depends only on the column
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

theorem column_votes (sub : T ⊆ A ×ˢ W) (nonneg : ∀ y ∈ W, 0 ≤ ϕ y)
    (unit : (∑ y ∈ W, ϕ y) ≤ 1) (x : V) :
    votes T (fun e => ϕ e.2) (fun e => e.1 = x) ≤ 1 := by
  let S := T.filter (fun e => e.1 = x)
  have mono : S.image Prod.snd ⊆ W := by
    intro y ym
    obtain ⟨e,em,rfl⟩ := mem_image.mp ym
    exact (mem_product.mp (sub (mem_filter.mp em).1)).2
  have inj : Set.InjOn Prod.snd (S : Set (V × V)) := by
    intro e em f fm eq
    exact Prod.ext ((mem_filter.mp em).2.trans (mem_filter.mp fm).2.symm) eq
  have t := sum_le_sum_of_subset_of_nonneg mono (fun y inW _ => nonneg y inW)
  rw [sum_image inj] at t
  rw [votes,← sum_filter]
  exact t.trans unit

/-- Any subset of the colored rectangle can be used. The average
failure bound enters through the maximum column weight. -/
theorem stable_columns [Fintype V] (h : Stable G R r s F)
    (sub : T ⊆ A ×ˢ W) (color : ∀ e ∈ T, Dye G e.1 e.2 r (F e.1 e.2))
    (nonneg : ∀ y ∈ W, 0 ≤ ϕ y) (unit : (∑ y ∈ W, ϕ y) ≤ 1)
    (cap : ∀ y ∈ W, ϕ y ≤ t) (tp : 0 ≤ t) :
    Ballots G A W R r F T (fun e => ϕ e.2) (s*t) :=
  ballots_of_stable h sub color (fun _ m => nonneg _ (mem_product.mp (sub m)).2)
    (column_votes sub nonneg unit) (fun _ m => cap _ (mem_product.mp (sub m)).2) tp

theorem Ballots.row_cost (b : Ballots G A W R r F T ω δ)
    (D : Finset V) :
    (∑ e ∈ T, ((D.card:ℝ)-(hits G D e.1).card)*ω e) ≤ vacancies G A D := by
  let miss (x : V) := (D.card:ℝ)-(hits G D x).card
  rw [vacancies_hits]
  have lower (x : V) : 0 ≤ miss x := sub_nonneg.mpr (hits_le G D x)
  have h := sum_le_sum (s := A) (fun x _ =>
    mul_le_mul_of_nonneg_left (b.unit x) (lower x))
  simp only [mul_one,votes,Finset.mul_sum] at h
  rw [sum_comm] at h
  apply le_trans _ h
  refine sum_le_sum fun e em => ?_
  have m := (mem_product.mp (b.rectangle em)).1
  rw [sum_eq_single_of_mem e.1 m]
  · simp [miss]
  · intro x _ ne
    rw [if_neg (Ne.symm ne),mul_zero]

end Erdos917.Profile
