import Erdos917.ProfileSplitCost

/-!
# Full orientation from either a row bound or the joint missing pair count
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

/-- A sufficient condition covering every normalized deletion at this row. -/
def Recover (G : SimpleGraph V) (A B C P Q : Finset V) (q θ : ℝ) (r : ℕ) (x : V) : Prop :=
  Restores G A B C P Q q x ∨ vacancies G B C < splitCost G A B C P Q q θ r x

theorem Pools.recover_full (h : Pools G A B C q θ P Q) (s : Parts G A B C O q θ r)
    (ax : x ∈ A) (good : Recover G A B C P Q q θ r x) (c : Dye G x y r f) :
    ((∀ v ∈ B, f v ≠ 2) ∧ ∀ w ∈ C, f w ≠ 1) ∨
    ((∀ v ∈ B, f v ≠ 1) ∧ ∀ w ∈ C, f w ≠ 2) := by
  rcases good with low|short
  · exact h.full s ax low c
  rcases le_total (group B f 2).card (group B f 1).card with less|more
  · obtain ⟨a,b⟩ := h.open_contains s ax c c.left (by decide) (by decide) (by decide) less
    exact .inl (h.clear_split s ax c c.left (by decide) (by decide) a b short)
  · obtain ⟨a,b⟩ := h.open_contains s ax c (tints_exchange c.left)
      (by decide) (by decide) (by decide) more
    exact .inr (h.clear_split s ax c (tints_exchange c.left) (by decide) (by decide) a b short)

theorem Pools.recover_B (h : Pools G A B C q θ P Q) (s : Parts G A B C O q θ r)
    (ax : x ∈ A) (good : Recover G A B C P Q q θ r x) (c : Dye G x y r f)
    (vb : v ∈ B) (eq : f v = 2) :
    (∀ u ∈ B, f u ≠ 1) ∧ (∀ w ∈ C, f w ≠ 2) :=
  (h.recover_full s ax good c).resolve_left fun t => t.1 v vb eq

theorem Pools.recover_C (h : Pools G A B C q θ P Q) (s : Parts G A B C O q θ r)
    (ax : x ∈ A) (good : Recover G A B C P Q q θ r x) (c : Dye G x y r f)
    (vc : v ∈ C) (eq : f v = 2) :
    (∀ u ∈ B, f u ≠ 2) ∧ (∀ w ∈ C, f w ≠ 1) :=
  (h.recover_full s ax good c).resolve_right fun t => t.2 v vc eq

theorem Pools.recover_first (h : Pools G A B C q θ P Q) (s : Parts G A B C O q θ r)
    (ax : x ∈ A) (good : Recover G A B C P Q q θ r x) (c : Dye G x y r f)
    (yb : y ∈ B) :
    (∀ u ∈ B, f u ≠ 2) ∧ (∀ w ∈ C, f w ≠ 1) := by
  have v := s.spoke_view ax c (by
    linarith only [s.BA_degree yb,Nat.cast_nonneg (α := ℝ) r])
  obtain ⟨z,zc,e⟩ := v.sees_third (Subset.refl C) (by
    linarith only [s.BC_degree yb,s.margin_q,Nat.cast_nonneg (α := ℝ) r])
  exact h.recover_C s ax good c zc e

theorem Pools.recover_last (h : Pools G A B C q θ P Q) (s : Parts G A B C O q θ r)
    (ax : x ∈ A) (good : Recover G A B C P Q q θ r x) (c : Dye G x y r f)
    (yc : y ∈ C) :
    (∀ u ∈ B, f u ≠ 1) ∧ (∀ w ∈ C, f w ≠ 2) := by
  have v := s.flip.spoke_view ax c (by
    linarith only [s.flip.BA_degree yc,Nat.cast_nonneg (α := ℝ) r])
  obtain ⟨z,zb,e⟩ := v.sees_third (Subset.refl B) (by
    linarith only [s.flip.BC_degree yc,s.margin_q,Nat.cast_nonneg (α := ℝ) r])
  exact h.recover_B s ax good c zb e

theorem Pools.recover_anchors (h : Pools G A B C q θ P Q) (s : Parts G A B C O q θ r)
    (sub : R ⊆ A) (good : ∀ x ∈ R, Recover G A B C P Q q θ r x) :
    Anchors G R B C r := by
  refine ⟨fun ax _ c => h.recover_full s (sub ax) (good _ ax) c,
    fun ax yb c => h.recover_first s (sub ax) (good _ ax) c yb,
    fun ax yc c => h.recover_last s (sub ax) (good _ ax) c yc⟩

end Erdos917.Profile
