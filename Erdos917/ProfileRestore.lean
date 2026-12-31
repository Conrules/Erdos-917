import Erdos917.ProfileFullShade
import Erdos917.ProfileOpenPool

/-!
# Recovering both full color restrictions from either missing degree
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

theorem Pools.full (h : Pools G A B C q θ P Q) (s : Parts G A B C O q θ r)
    (ax : x ∈ A) (good : Restores G A B C P Q q x) (c : Dye G x y r f) :
    ((∀ v ∈ B, f v ≠ 2) ∧ ∀ w ∈ C, f w ≠ 1) ∨
    ((∀ v ∈ B, f v ≠ 1) ∧ ∀ w ∈ C, f w ≠ 2) := by
  rcases h.open_dichotomy s ax c with l|u
  · exact .inl (s.clear_both ax c c.left (by decide) (by decide) good l)
  · exact .inr (s.clear_both ax c (tints_exchange c.left) (by decide) (by decide) good u)

theorem Pools.fixed_B (h : Pools G A B C q θ P Q) (s : Parts G A B C O q θ r)
    (ax : x ∈ A) (good : Restores G A B C P Q q x) (c : Dye G x y r f)
    (vb : v ∈ B) (eq : f v = 2) :
    (∀ u ∈ B, f u ≠ 1) ∧ (∀ w ∈ C, f w ≠ 2) :=
  (h.full s ax good c).resolve_left fun t => t.1 v vb eq

theorem Pools.fixed_C (h : Pools G A B C q θ P Q) (s : Parts G A B C O q θ r)
    (ax : x ∈ A) (good : Restores G A B C P Q q x) (c : Dye G x y r f)
    (vc : v ∈ C) (eq : f v = 2) :
    (∀ u ∈ B, f u ≠ 2) ∧ (∀ w ∈ C, f w ≠ 1) :=
  (h.full s ax good c).resolve_right fun t => t.2 v vc eq

theorem Pools.row_first (h : Pools G A B C q θ P Q) (s : Parts G A B C O q θ r)
    (ax : x ∈ A) (good : Restores G A B C P Q q x) (c : Dye G x y r f)
    (yb : y ∈ B) :
    (∀ u ∈ B, f u ≠ 2) ∧ (∀ w ∈ C, f w ≠ 1) := by
  have v := s.spoke_view ax c (by
    linarith only [s.BA_degree yb,Nat.cast_nonneg (α := ℝ) r])
  obtain ⟨z,zc,e⟩ := v.sees_third (Subset.refl C) (by
    linarith only [s.BC_degree yb,s.margin_q,Nat.cast_nonneg (α := ℝ) r])
  exact h.fixed_C s ax good c zc e

theorem Pools.row_last (h : Pools G A B C q θ P Q) (s : Parts G A B C O q θ r)
    (ax : x ∈ A) (good : Restores G A B C P Q q x) (c : Dye G x y r f)
    (yc : y ∈ C) :
    (∀ u ∈ B, f u ≠ 1) ∧ (∀ w ∈ C, f w ≠ 2) := by
  have v := s.flip.spoke_view ax c (by
    linarith only [s.flip.BA_degree yc,Nat.cast_nonneg (α := ℝ) r])
  obtain ⟨z,zb,e⟩ := v.sees_third (Subset.refl B) (by
    linarith only [s.flip.BC_degree yc,s.margin_q,Nat.cast_nonneg (α := ℝ) r])
  exact h.fixed_B s ax good c zb e

theorem Pools.full_anchors (h : Pools G A B C q θ P Q) (s : Parts G A B C O q θ r)
    (sub : R ⊆ A) (good : ∀ x ∈ R, Restores G A B C P Q q x) :
    Anchors G R B C r := by
  refine ⟨fun ax _ c => h.full s (sub ax) (good _ ax) c,
    fun ax yb c => h.row_first s (sub ax) (good _ ax) c yb,
    fun ax yc c => h.row_last s (sub ax) (good _ ax) c yc⟩

end Erdos917.Profile
