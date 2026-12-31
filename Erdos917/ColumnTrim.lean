import Erdos917.BridgeCount
import Erdos917.Private
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Choosing positions with a uniform bound on rank increments
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y J D W : Type*}
  [AddCommGroup D] [Module ℚ D]
  [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]

/-- The subspace spanned by the vectors in a set of positions. -/
noncomputable def rows (a : X → D) (S : Finset X) : Submodule ℚ D :=
  span ℚ (a '' (S : Set X))

theorem row_mem {a : X → D} {S : Finset X} {x : X} (h : x ∈ S) :
    a x ∈ rows a S :=
  subset_span ⟨x, h, rfl⟩

theorem rows_mono {a : X → D} {S T : Finset X} (h : S ⊆ T) :
    rows a S ≤ rows a T :=
  span_mono (Set.image_mono h)

/-- After trimming, exposing the remaining positions in any order
costs at most one dimension per t newly exposed positions. -/
def Trimmed (t : ℕ) (a : X → D) (S : Finset X) : Prop :=
  ∀ T ⊆ S, t * finrank ℚ (rows a S) + T.card ≤
    t * finrank ℚ (rows a T) + S.card

/-- Choose one restriction before seeing any of the linear maps. -/
theorem trim (t : ℕ) (a : X → D) (S : Finset X) :
    ∃ R ⊆ S, Trimmed t a R ∧
      S.card ≤ R.card + t * finrank ℚ (rows a S) := by
  obtain ⟨R, hR, opt⟩ := exists_min_image S.powerset
    (fun T => t * finrank ℚ (rows a T) + (S.card - T.card))
    ⟨S, mem_powerset.mpr (Subset.refl _)⟩
  have rs := mem_powerset.mp hR
  have cs := card_le_card rs
  refine ⟨R, rs, ?_, ?_⟩
  · intro T tr
    have ts := Subset.trans tr rs
    have ct := card_le_card ts
    have h := opt T (mem_powerset.mpr ts)
    omega
  · have h := opt S (mem_powerset.mpr (Subset.refl _))
    omega

variable [FiniteDimensional ℚ D]

theorem image_increment (U R : Submodule ℚ D) (B : Submodule ℚ W)
    (f : D →ₗ[ℚ] W) (le : U ≤ R) (old : U.map f ≤ B) :
    finrank ℚ ↥(B ⊔ R.map f) + finrank ℚ U ≤ finrank ℚ B + finrank ℚ R := by
  obtain ⟨K, hK⟩ := U.exists_isCompl
  have eq : U ⊔ (K ⊓ R) = R := by
    rw [← sup_inf_assoc_of_le K le, hK.sup_eq_top, top_inf_eq]
  have es : U ⊓ (K ⊓ R) = ⊥ := by
    rw [← inf_assoc, hK.inf_eq_bot, bot_inf_eq]
  have decomp := U.finrank_sup_add_finrank_inf_eq (K ⊓ R)
  rw [eq, es, finrank_bot] at decomp
  have bd := B.finrank_sup_add_finrank_inf_eq ((K ⊓ R).map f)
  have bound := finrank_map_le f (K ⊓ R)
  have id : B ⊔ R.map f = B ⊔ (K ⊓ R).map f := by
    calc
      B ⊔ R.map f = B ⊔ (U ⊔ (K ⊓ R)).map f := by rw [eq]
      _ = _ := by rw [Submodule.map_sup, ← sup_assoc, sup_eq_left.mpr old]
  rw [id]
  omega

theorem Trimmed.increment {t : ℕ} {a : X → D} {R T : Finset X}
    (tr : Trimmed t a R) (sub : T ⊆ R)
    (B : Submodule ℚ W) (f : D →ₗ[ℚ] W)
    (old : ∀ x ∈ T, f (a x) ∈ B) :
    t * finrank ℚ ↥(B ⊔ (rows a R).map f) + T.card ≤
      t * finrank ℚ B + R.card := by
  have inside : (rows a T).map f ≤ B := by
    rw [map_le_iff_le_comap, rows, span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact old x hx
  have h := Nat.mul_le_mul_left t (image_increment _ _ B f (rows_mono sub) inside)
  rw [Nat.mul_add, Nat.mul_add] at h
  have step := tr T sub
  omega

end Erdos917.ColumnElim
