import Erdos917.ProfileJointCost
import Erdos917.ProfileVacantRemainder

/-!
# Sparse sets forced by a reversal and the available size thresholds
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

/-- Each exceptional vertex has few neighbors outside the other exceptional set. -/
structure SparsePair (G : SimpleGraph V) (B C : Finset V) (τ : ℝ) (P Q : Finset V) : Prop where
  left : P ⊆ B
  right : Q ⊆ C
  toC : SparseTo G P (C \ Q) τ
  toB : SparseTo G Q (B \ P) τ

/-- These two sets satisfy stronger estimates depending on a single row.
The parameter δ assigns part of the extra degree to the first shore. -/
structure Reversal (G : SimpleGraph V) (B C : Finset V)
    (τ Ω δ : ℝ) (X Y : Finset V) : Prop where
  left : X ⊆ B
  right : Y ⊆ C
  low : 0 ≤ δ
  high : δ ≤ Ω
  fromX : SparseTo G X (C \ Y) (τ-(Ω-δ))
  fromY : SparseTo G Y (B \ X) (τ-δ)
  hitX : δ ≤ X.card
  hitY : Ω-δ ≤ Y.card
  smallX : 2*(X.card:ℝ) < B.card-τ+δ
  smallY : 2*(Y.card:ℝ) < C.card-τ+Ω-δ

structure CutRange (G : SimpleGraph V) (B C : Finset V) (τ Ω g t : ℝ) : Prop where
  side : (B.card:ℝ) = τ+g
  other : (C.card:ℝ) = τ+t
  order : t ≤ g
  few : 4*vacancies G B C < 2*(g+Ω)*t-Ω^2

theorem Reversal.sparse (s : Reversal G B C τ Ω δ X Y) : SparsePair G B C τ X Y := by
  exact ⟨s.left,s.right,fun x m => (s.fromX x m).trans
    (sub_le_self _ (sub_nonneg.mpr s.high)),
    fun y m => (s.fromY y m).trans (sub_le_self _ s.low)⟩

theorem SparsePair.union (s : SparsePair G B C τ P Q) (d : SparsePair G B C τ X Y) :
    SparsePair G B C τ (P ∪ X) (Q ∪ Y) := by
  refine ⟨union_subset s.left d.left,union_subset s.right d.right,?_,?_⟩
  · intro w m
    rcases mem_union.mp m with l|r'
    · exact s.toC.shrink (sdiff_subset_sdiff (Subset.refl _) subset_union_left) w l
    · exact d.toC.shrink (sdiff_subset_sdiff (Subset.refl _) subset_union_right) w r'
  · intro w m
    rcases mem_union.mp m with l|r'
    · exact s.toB.shrink (sdiff_subset_sdiff (Subset.refl _) subset_union_left) w l
    · exact d.toB.shrink (sdiff_subset_sdiff (Subset.refl _) subset_union_right) w r'

theorem CutRange.gap (c : CutRange G B C τ Ω g t) (lo : 0 ≤ δ) (hi : δ ≤ Ω) :
    2*vacancies G B C < (g+δ)*(t+Ω-δ) := by
  linarith only [shifted_product c.order lo hi,c.few,sq_nonneg Ω]

theorem Reversal.reserve (d : Reversal G B C τ Ω δ X Y) (c : CutRange G B C τ Ω g t)
    (s : SparsePair G B C τ P Q) (xp : X ⊆ P) (yq : Y ⊆ Q) :
    P.card*(t+Ω-δ-Q.card)+Q.card*(g+δ-P.card) + vacancies G (B \ P) (C \ Q) ≤
      vacancies G B C := by
  have e := split_keep s.left s.right xp yq s.toC s.toB d.fromX d.fromY d.hitX d.hitY
  rw [c.side,c.other] at e
  linarith only [e]

theorem Reversal.price (d : Reversal G B C τ Ω δ X Y) (c : CutRange G B C τ Ω g t)
    (s : SparsePair G B C τ P Q) (xp : X ⊆ P) (yq : Y ⊆ Q) :
    P.card*(t+Ω-δ-Q.card)+Q.card*(g+δ-P.card) ≤ vacancies G B C := by
  linarith only [d.reserve c s xp yq,vacancies_nonneg G (B \ P) (C \ Q)]

theorem Reversal.cross (d : Reversal G B C τ Ω δ X Y) (c : CutRange G B C τ Ω g t)
    (s : SparsePair G B C τ P Q) (xp : X ⊆ P) (yq : Y ⊆ Q) :
    g+δ ≤ 2*(P.card:ℝ) ↔ t+Ω-δ ≤ 2*(Q.card:ℝ) :=
  shifted_sides (c.gap d.low d.high) (d.price c s xp yq)

end Erdos917.Profile
