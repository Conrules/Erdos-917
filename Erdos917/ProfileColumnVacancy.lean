import Erdos917.ProfileCommonColors
import Erdos917.ProfilePriced

/-!
# A reversed color forces missing neighbors at the column of the deletion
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

/-- Columns that miss more than the row allowance in the other part. -/
noncomputable def thinCols (G : SimpleGraph V) (W C : Finset V) (τ : ℝ) :=
  W.filter fun y => τ < (C.card:ℝ)-(hits G C y).card

theorem Parts.reversed_column (s : Parts G A B C O q θ r) (ax : x ∈ A)
    (yb : y ∈ B) (c : Dye G x y r f) (ub : u ∈ B) (color : f u = 2) :
    A.card*q < (C.card:ℝ)-(hits G C y).card := by
  have v := s.spoke_view ax c (by
    linarith only [s.BA_degree yb,Nat.cast_nonneg (α := ℝ) r])
  have h := v.blocked_degree C y (by decide : (2:Fin 5) ≠ 4) v.third color
  rw [near_hits,near_hits] at h
  have j : ((hits G C u).card:ℝ)+(hits G C y).card ≤ (C.card:ℝ)+r :=
    by exact_mod_cast h
  linarith only [j,s.BC_degree ub]

theorem Parts.column_full (s : Parts G A B C O q θ r) (ax : x ∈ A)
    (yb : y ∈ B) (c : Dye G x y r f)
    (good : (C.card:ℝ)-(hits G C y).card ≤ A.card*q) :
    (∀ u ∈ B, f u ≠ 2) ∧ (∀ v ∈ C, f v ≠ 1) := by
  have e : group B f 2 = ∅ := by
    apply eq_empty_of_forall_notMem
    intro u m
    obtain ⟨ub,h⟩ := group_eq.mp m
    exact not_lt.mpr good (s.reversed_column ax yb c ub h)
  apply s.clear_one ax c c.left (by decide) (by decide)
  rw [e,card_empty,Nat.cast_zero]
  exact (s.rowGap_pos ax).le

theorem thin_vacancies (G : SimpleGraph V) (W C Q : Finset V) (τ : ℝ) :
    ((thinCols G W C τ).card:ℝ)*(τ-Q.card) ≤ vacancies G W (C \ Q) := by
  refine le_trans ?_ (vacancies_mono (C := C \ Q)
    (show thinCols G W C τ ⊆ W from filter_subset _ _))
  rw [vacancies_hits]
  have bound (y : V) (m : y ∈ thinCols G W C τ) :
      τ-Q.card ≤ ((C \ Q).card:ℝ)-(hits G (C \ Q) y).card := by
    have a := (mem_filter.mp m).2
    have b : ((hits G (C \ Q) y).card:ℝ) ≤ (hits G C y).card := by
      apply Nat.cast_le.mpr
      apply card_le_card
      intro z hz
      exact hits_iff.mpr ⟨sdiff_subset (hits_sub hz),(hits_iff.mp hz).2⟩
    have d : (C.card:ℝ) ≤ ((C \ Q).card:ℝ)+Q.card := by
      exact_mod_cast (show C.card ≤ (C \ Q).card+Q.card by
        have e := card_le_card (show C ⊆ (C \ Q) ∪ Q from fun v hv => by
          by_cases h : v ∈ Q
          · exact mem_union_right _ h
          exact mem_union_left _ (mem_sdiff.mpr ⟨hv,h⟩))
        exact e.trans (card_union_le _ _))
    linarith only [a,b,d]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum bound

end Erdos917.Profile
