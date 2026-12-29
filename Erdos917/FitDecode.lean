import Erdos917.FitCount
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# A family of labeled occurrences for each witness incidence
-/

namespace Erdos917.TraceFit
open Finset SimpleGraph Submodule Module
open scoped Classical

variable {V C R : Type*} [Fintype C] [Fintype R] {G : SimpleGraph V}
  {X : Finset V} {P : V → V → Prop} {k t : ℕ}
  {z : C → V} {U : R → C → ℚ} {x p : V} {c : C}

/-- A distinguished occurrence can be read off on its own fiber.
On other fibers meeting the test set we require only the neighborhood constraint. -/
def Readable (G : SimpleGraph V) (X : Finset V)
    (z : C → V) (U : R → C → ℚ) (p x : V) (c : C) : Prop :=
  z c = x ∧ ∃ a, value U a c = 1 ∧
    ∀ b, z b ∈ X → value U a b ≠ 0 → G.Adj p (z b) ∧ (z b = x → b = c)

/-- Each incidence is allowed a different choice of k occurrences. -/
def Repeated (G : SimpleGraph V) (X : Finset V) (P : V → V → Prop)
    (z : C → V) (U : R → C → ℚ) (k : ℕ) : Prop :=
  ∀ p x, x ∈ X → G.Adj p x → P p x →
    ∃ e : Fin k ↪ C, ∀ i, Readable G X z U p x (e i)

noncomputable def tag (c : C) : ℚ := ((Fintype.equivFin C c).val : ℚ)

theorem tag_injective : Function.Injective (tag (C:=C)) := by
  intro i j h
  exact (Fintype.equivFin C).injective (Fin.ext (Nat.cast_injective h))

theorem decode (e : Fin k ↪ C) (i : Fin k) :
    ∃ b : Fin k → ℚ, ∀ j : Fin k,
      ∑ l, b l * tag (e l) ^ j.val = if i = j then 1 else 0 := by
  let M := Matrix.vandermonde (fun l => tag (e l))
  have nz : M.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr
    (tag_injective.comp e.injective)
  refine ⟨fun l => M⁻¹ i l,fun j => ?_⟩
  change (M⁻¹ * M) i j = _
  rw [Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr nz), Matrix.one_apply]

theorem repeated_of_count (h : ∀ p x, x ∈ X → G.Adj p x → P p x →
    k ≤ (univ.filter (Readable G X z U p x)).card) :
    Repeated G X P z U k := by
  intro p x hx px ok
  let S := univ.filter (Readable G X z U p x)
  have size : Fintype.card (Fin k) ≤ Fintype.card S := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact h p x hx px ok
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  exact ⟨e.trans (Function.Embedding.subtype _),fun i => (mem_filter.mp (e i).property).2⟩

end Erdos917.TraceFit
