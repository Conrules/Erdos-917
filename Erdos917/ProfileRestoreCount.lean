import Erdos917.ProfileRestore

/-!
# Counting unrecovered rows using each shore separately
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

noncomputable def restored (G : SimpleGraph V) (A B C P Q : Finset V) (q : ℝ) : Finset V :=
  A.filter (Restores G A B C P Q q)

theorem restored_iff : x ∈ restored G A B C P Q q ↔
    x ∈ A ∧ Restores G A B C P Q q x :=
  mem_filter

theorem Pools.restored_anchors (h : Pools G A B C q θ P Q) (s : Parts G A B C O q θ r) :
    Anchors G (restored G A B C P Q q) B C r :=
  h.full_anchors s (fun _ m => (restored_iff.mp m).1) (fun _ m => (restored_iff.mp m).2)

/-- The loss is charged only to the rows that are discarded. -/
theorem discarded_cost
    (low : ∀ x ∈ U, rowGap G A B x q ≤ t) :
    (U.card:ℝ)*(A.card*q-t) ≤ vacancies G U B := by
  rw [vacancies_hits]
  calc
    _ = ∑ _x ∈ U, (A.card*q-t) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro x hx
      have a := low x hx
      unfold rowGap at a
      linarith only [a]

theorem restored_cost (G : SimpleGraph V) (A B C P Q : Finset V) (q : ℝ) :
    let W := restored G A B C P Q q
    ((A.card:ℝ)-W.card)*(A.card*q-P.card) + vacancies G W B ≤ vacancies G A B ∧
    ((A.card:ℝ)-W.card)*(A.card*q-Q.card) + vacancies G W C ≤ vacancies G A C := by
  let W := restored G A B C P Q q
  have sub : W ⊆ A := filter_subset _ _
  have low (x : V) (m : x ∈ A \ W) :
      rowGap G A B x q ≤ P.card ∧ rowGap G A C x q ≤ Q.card := by
    obtain ⟨ax,no⟩ := mem_sdiff.mp m
    have h : ¬Restores G A B C P Q q x := fun hx => no (restored_iff.mpr ⟨ax,hx⟩)
    exact ⟨(lt_of_not_ge fun e => h (.inl e)).le,(lt_of_not_ge fun e => h (.inr e)).le⟩
  have card : ((A \ W).card:ℝ) = (A.card:ℝ)-W.card := by
    rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
  have a := discarded_cost (A := A) (fun x m => (low x m).1)
  have b := discarded_cost (A := A) (fun x m => (low x m).2)
  rw [card] at a b
  exact ⟨by linarith only [a,vacancies_split (G := G) (C := B) sub],
    by linarith only [b,vacancies_split (G := G) (C := C) sub]⟩

end Erdos917.Profile
