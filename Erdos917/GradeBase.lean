import Erdos917.ColumnStep

/-!
# Nested minimizing sets for the rank of a column
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y J D : Type*}
  [AddCommGroup D] [Module ℚ D] [FiniteDimensional ℚ D]

variable {L i : ℕ} {a : X → D} {N R S : Finset X}

/-- An optimum against extensions only, at price i/L per position. -/
def Best (L i : ℕ) (a : X → D) (N R : Finset X) : Prop :=
  R ⊆ N ∧ ∀ T, R ⊆ T → T ⊆ N →
    L * finrank ℚ (rows a R) + i * T.card ≤
    L * finrank ℚ (rows a T) + i * R.card

/-- The previous optimum must stay in the next set. -/
def Advances (L i : ℕ) (a : X → D) (N R S : Finset X) : Prop :=
  R ⊆ S ∧ S ⊆ N ∧ ∀ T, R ⊆ T → T ⊆ N →
    L * finrank ℚ (rows a S) + i * T.card ≤
    L * finrank ℚ (rows a T) + i * S.card

theorem rank_growth (a : X → D) (h : R ⊆ N) :
    finrank ℚ (rows a N) + R.card ≤ finrank ℚ (rows a R) + N.card := by
  have le : rows a N ≤ rows a R ⊔ rows a (N \ R) := by
    rw [rows, span_le]
    rintro _ ⟨x, hx, rfl⟩
    by_cases hr : x ∈ R
    · exact (le_sup_left : rows a R ≤ rows a R ⊔ rows a (N \ R)) (row_mem hr)
    · exact (le_sup_right : rows a (N \ R) ≤ rows a R ⊔ rows a (N \ R))
        (row_mem (mem_sdiff.mpr ⟨hx,hr⟩))
  have e := (rows a R).finrank_sup_add_finrank_inf_eq (rows a (N \ R))
  have b := finrank_mono le
  have c := rows_bound a (N \ R)
  have r := card_sdiff_add_card_eq_card h
  omega

theorem advance_exists (L i : ℕ) (a : X → D) (h : R ⊆ N) :
    ∃ S, Advances L i a N R S ∧ (L ≤ i → S = N) := by
  by_cases top : L ≤ i
  · refine ⟨N, ⟨h, Subset.refl _, ?_⟩, fun _ => rfl⟩
    intro T _ tn
    have b := Nat.mul_le_mul_left L (rank_growth a tn)
    have d := Nat.mul_le_mul_right (N.card - T.card) top
    rw [Nat.mul_add, Nat.mul_add] at b
    rw [Nat.mul_sub, Nat.mul_sub] at d
    have le := Nat.mul_le_mul_left i (card_le_card tn)
    omega
  · let F := N.powerset.filter (fun T => R ⊆ T)
    obtain ⟨S, hS, opt⟩ := exists_min_image F
      (fun T => L * finrank ℚ (rows a T) + i * (N.card - T.card))
      ⟨R, mem_filter.mpr ⟨mem_powerset.mpr h, Subset.refl _⟩⟩
    have sn := mem_powerset.mp (mem_filter.mp hS).1
    refine ⟨S, ⟨(mem_filter.mp hS).2, sn, ?_⟩, fun hi => (top hi).elim⟩
    intro T rt tn
    have b := opt T (mem_filter.mpr ⟨mem_powerset.mpr tn, rt⟩)
    rw [Nat.mul_sub, Nat.mul_sub] at b
    have c := Nat.mul_le_mul_left i (card_le_card sn)
    have d := Nat.mul_le_mul_left i (card_le_card tn)
    omega

omit [FiniteDimensional ℚ D] in
theorem Advances.best (h : Advances L i a N R S) : Best L i a N S :=
  ⟨h.2.1, fun T st => h.2.2 T (h.1.trans st)⟩


end Erdos917.ColumnElim
