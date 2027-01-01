import Erdos917.ProfileCommonColors
import Erdos917.ProfileSplitFloor

/-!
# The recovery test remains valid at the improved threshold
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

theorem SparsePair.recover (h : SparsePair G B C (A.card*q) P Q)
    (s : Parts G A B C O q θ r) (ax : x ∈ A)
    (good : Recover G A B C P Q q θ r x) (c : Dye G x y r f)
    (t : Tints G x f r {i,j}) (di : i ≠ 4) (dj : j ≠ 4)
    (sub : group B f j ⊆ P) (other : group C f i ⊆ Q) :
    (∀ u ∈ B, f u ≠ j) ∧ (∀ v ∈ C, f v ≠ i) := by
  rcases le_or_gt ((group B f j).card:ℝ) (rowGap G A B x q) with le|hiB
  · exact s.clear_one ax c t di dj le
  rcases le_or_gt ((group C f i).card:ℝ) (rowGap G A C x q) with le|hiC
  · exact (s.flip.clear_one ax c (tints_exchange t) dj di le).symm
  exfalso
  rcases good with (low|low)|few
  · exact not_lt.mpr ((Nat.cast_le.mpr (card_le_card sub)).trans low) hiB
  · exact not_lt.mpr ((Nat.cast_le.mpr (card_le_card other)).trans low) hiC
  have v := s.open_view ax c
  have d := residual_cost h.left h.right sub other h.toC h.toB
    (v.shade_sparse (tints_exchange t) dj) (v.shade_sparse t di)
    (by linarith only [hiB,Nat.cast_nonneg (α := ℝ) r])
    (by linarith only [hiC,Nat.cast_nonneg (α := ℝ) r])
  rw [s.side,s.other] at d
  unfold splitCost at few
  linarith only [d,few]

theorem Parts.window_full (s : Parts G A B C O q θ r)
    (range : ShiftWindow G A B C q θ r Ω) (h : CommonPair G B C (A.card*q) Ω (A.card*(1-θ)) (A.card*θ) P Q)
    (ax : x ∈ A) (good : Recover G A B C P Q q θ r x) (c : Dye G x y r f) :
    ((∀ v ∈ B, f v ≠ 2) ∧ ∀ w ∈ C, f w ≠ 1) ∨
    ((∀ v ∈ B, f v ≠ 1) ∧ ∀ w ∈ C, f w ≠ 2) := by
  rcases le_total (group B f 2).card (group B f 1).card with less|more
  · obtain ⟨a,b⟩ := s.window_groups ax range h c c.left (by decide) (by decide) (by decide) less
    exact .inl (h.sparse.recover s ax good c c.left (by decide) (by decide) a b)
  · obtain ⟨a,b⟩ := s.window_groups ax range h c (tints_exchange c.left)
      (by decide) (by decide) (by decide) more
    exact .inr (h.sparse.recover s ax good c (tints_exchange c.left) (by decide) (by decide) a b)

theorem Parts.window_recovered (s : Parts G A B C O q θ r)
    (range : ShiftWindow G A B C q θ r Ω) (h : CommonPair G B C (A.card*q) Ω (A.card*(1-θ)) (A.card*θ) P Q) :
    Anchors G (recovered G A B C P Q q θ r) B C r := by
  refine ⟨fun ax _ c => s.window_full range h (recovered_iff.mp ax).1 (recovered_iff.mp ax).2 c,?_,?_⟩
  · intro x y f xm yb c
    obtain ⟨ax,good⟩ := recovered_iff.mp xm
    have v := s.spoke_view ax c (by
      linarith only [s.BA_degree yb,Nat.cast_nonneg (α := ℝ) r])
    obtain ⟨z,zc,e⟩ := v.sees_third (Subset.refl C) (by
      linarith only [s.BC_degree yb,s.margin_q,Nat.cast_nonneg (α := ℝ) r])
    exact (s.window_full range h ax good c).resolve_right fun w => w.2 z zc e
  · intro x y f xm yc c
    obtain ⟨ax,good⟩ := recovered_iff.mp xm
    have v := s.flip.spoke_view ax c (by
      linarith only [s.flip.BA_degree yc,Nat.cast_nonneg (α := ℝ) r])
    obtain ⟨z,zb,e⟩ := v.sees_third (Subset.refl B) (by
      linarith only [s.flip.BC_degree yc,s.margin_q,Nat.cast_nonneg (α := ℝ) r])
    exact (s.window_full range h ax good c).resolve_left fun w => w.1 z zb e

theorem Parts.common_full (s : Parts G A B C O q θ r)
    (range : SplitRange G A B C q θ r) (h : CommonSets G A B C q θ r P Q)
    (ax : x ∈ A) (good : Recover G A B C P Q q θ r x) (c : Dye G x y r f) :
    ((∀ v ∈ B, f v ≠ 2) ∧ ∀ w ∈ C, f w ≠ 1) ∨
    ((∀ v ∈ B, f v ≠ 1) ∧ ∀ w ∈ C, f w ≠ 2) :=
  s.window_full (s.standard_window range) h ax good c

theorem Parts.common_recovered (s : Parts G A B C O q θ r)
    (range : SplitRange G A B C q θ r) (h : CommonSets G A B C q θ r P Q) :
    Anchors G (recovered G A B C P Q q θ r) B C r :=
  s.window_recovered (s.standard_window range) h

end Erdos917.Profile
