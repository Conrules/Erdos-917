import Erdos917.ProfileShiftedColor
import Erdos917.ProfileSplitCost

/-!
# One pair of exceptional sets for every normalized deletion at a row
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

abbrev CommonSets (G : SimpleGraph V) (A B C : Finset V)
    (q θ : ℝ) (r : ℕ) (P Q : Finset V) :=
  CommonPair G B C (A.card*q) (A.card*q-r) (A.card*(1-θ)) (A.card*θ) P Q

theorem Parts.window_groups (s : Parts G A B C O q θ r) (ax : x ∈ A)
    (range : ShiftWindow G A B C q θ r Ω) (sets : CommonPair G B C (A.card*q) Ω (A.card*(1-θ)) (A.card*θ) P Q)
    (c : Dye G x y r f) (pair : Tints G x f r {i,j})
    (di : i ≠ 4) (dj : j ≠ 4) (ij : i ≠ j)
    (order : (group B f j).card ≤ (group B f i).card) :
    group B f j ⊆ P ∧ group C f i ⊆ Q := by
  have empty (h : (∀ u ∈ B, f u ≠ j) ∧ (∀ v ∈ C, f v ≠ i)) :
      group B f j ⊆ P ∧ group C f i ⊆ Q := by
    exact ⟨fun u m => False.elim (h.1 u (group_eq.mp m).1 (group_eq.mp m).2),
      fun v m => False.elim (h.2 v (group_eq.mp m).1 (group_eq.mp m).2)⟩
  rcases le_or_gt ((group B f j).card:ℝ) (rowGap G A B x q) with le|hiB
  · exact empty (s.clear_one ax c pair di dj le)
  rcases le_or_gt ((group C f i).card:ℝ) (rowGap G A C x q) with le|hiC
  · exact empty (s.flip.clear_one ax c (tints_exchange pair) dj di le).symm
  obtain ⟨lo,hi,sub⟩ := range.row x ax
  have v := s.open_view ax c
  obtain ⟨a,b⟩ := s.window_classes ax range c pair di dj ij order rfl
  refine sets.includeAll _ _ (rowGap G A B x q-r)
    ⟨group_sub,group_sub,lo,hi,?_,v.shade_sparse pair di,?_,?_,a,b⟩
  · intro z zm
    have l := v.shade_sparse (B := C) (C := B) (q := q)
      (tints_exchange pair) dj z zm
    exact l.trans (sub_le_sub_left sub _)
  · linarith only [hiB,Nat.cast_nonneg (α := ℝ) r]
  · linarith only [hiC,sub,Nat.cast_nonneg (α := ℝ) r]

theorem Parts.window_choice (s : Parts G A B C O q θ r)
    (range : ShiftWindow G A B C q θ r Ω) (sets : CommonPair G B C (A.card*q) Ω (A.card*(1-θ)) (A.card*θ) P Q)
    (ax : x ∈ A) (c : Dye G x y r f) :
    ((∀ v ∈ B \ P, f v ≠ 2) ∧ ∀ w ∈ C \ Q, f w ≠ 1) ∨
    ((∀ v ∈ B \ P, f v ≠ 1) ∧ ∀ w ∈ C \ Q, f w ≠ 2) := by
  have avoid {U W : Finset V} {k : Fin 5} (sub : group U f k ⊆ W) :
      ∀ z ∈ U \ W, f z ≠ k := by
    intro z hz e
    exact (mem_sdiff.mp hz).2 (sub (group_eq.mpr ⟨(mem_sdiff.mp hz).1,e⟩))
  rcases le_total (group B f 2).card (group B f 1).card with less|more
  · obtain ⟨a,b⟩ := s.window_groups ax range sets c c.left
      (by decide) (by decide) (by decide) less
    exact .inl ⟨avoid a,avoid b⟩
  · obtain ⟨a,b⟩ := s.window_groups ax range sets c (tints_exchange c.left)
      (by decide) (by decide) (by decide) more
    exact .inr ⟨avoid a,avoid b⟩

theorem Parts.window_sets (s : Parts G A B C O q θ r)
    (range : ShiftWindow G A B C q θ r Ω) :
    ∃ P Q, CommonPair G B C (A.card*q) Ω (A.card*(1-θ)) (A.card*θ) P Q ∧ Anchors G A (B \ P) (C \ Q) r := by
  obtain ⟨P,Q,h⟩ := s.common_pair range.cut
  refine ⟨P,Q,h,?_,?_,?_⟩
  · exact fun ax _ c => s.window_choice range h ax c
  · intro x y f ax yb c
    have v := s.spoke_view ax c (by
      linarith only [s.BA_degree (mem_sdiff.mp yb).1,Nat.cast_nonneg (α := ℝ) r])
    obtain ⟨z,zc,e⟩ := v.sees_third (show C \ Q ⊆ C from sdiff_subset)
      (by linarith only [h.outsideB y yb,s.margin_q,Nat.cast_nonneg (α := ℝ) r])
    exact (s.window_choice range h ax c).resolve_right fun w => w.2 z zc e
  · intro x y f ax yc c
    have v := s.flip.spoke_view ax c (by
      linarith only [s.flip.BA_degree (mem_sdiff.mp yc).1,Nat.cast_nonneg (α := ℝ) r])
    obtain ⟨z,zb,e⟩ := v.sees_third (show B \ P ⊆ B from sdiff_subset)
      (by linarith only [h.outsideC y yc,s.margin_q,Nat.cast_nonneg (α := ℝ) r])
    exact (s.window_choice range h ax c).resolve_left fun w => w.1 z zb e

theorem Parts.common_classes (s : Parts G A B C O q θ r) (ax : x ∈ A)
    (range : SplitRange G A B C q θ r) (sets : CommonSets G A B C q θ r P Q)
    (c : Dye G x y r f) (pair : Tints G x f r {i,j})
    (di : i ≠ 4) (dj : j ≠ 4) (ij : i ≠ j)
    (order : (group B f j).card ≤ (group B f i).card) :
    group B f j ⊆ P ∧ group C f i ⊆ Q :=
  s.window_groups ax (s.standard_window range) sets c pair di dj ij order

theorem Parts.common_dichotomy (s : Parts G A B C O q θ r)
    (range : SplitRange G A B C q θ r) (sets : CommonSets G A B C q θ r P Q)
    (ax : x ∈ A) (c : Dye G x y r f) :
    ((∀ v ∈ B \ P, f v ≠ 2) ∧ ∀ w ∈ C \ Q, f w ≠ 1) ∨
    ((∀ v ∈ B \ P, f v ≠ 1) ∧ ∀ w ∈ C \ Q, f w ≠ 2) :=
  s.window_choice (s.standard_window range) sets ax c

theorem Parts.uniform_sets (s : Parts G A B C O q θ r)
    (range : SplitRange G A B C q θ r) :
    ∃ P Q, CommonSets G A B C q θ r P Q ∧ Anchors G A (B \ P) (C \ Q) r :=
  s.window_sets (s.standard_window range)

end Erdos917.Profile
