import Erdos917.ProfileReversal
import Erdos917.ProfileCrossing

/-!
# Adding another pair of reversed classes preserves the size bounds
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

theorem Reversal.additional (d : Reversal G B C τ Ω η X Y)
    (c : CutRange G B C τ Ω g t) (s : SparsePair G B C τ P Q) :
    (X \ P).card*(t+Ω-η-Q.card-(Y \ Q).card) +
      (Y \ Q).card*(g+η-P.card-(X \ P).card) ≤ vacancies G (B \ P) (C \ Q) := by
  have xp := sdiff_subset_sdiff d.left (Subset.refl P)
  have yq := sdiff_subset_sdiff d.right (Subset.refl Q)
  have a : (C \ Q) \ (Y \ Q) ⊆ C \ Y := by
    intro v hv
    obtain ⟨m,no⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,
      fun h => no (mem_sdiff.mpr ⟨h,(mem_sdiff.mp m).2⟩)⟩
  have b : (B \ P) \ (X \ P) ⊆ B \ X := by
    intro v hv
    obtain ⟨m,no⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,
      fun h => no (mem_sdiff.mpr ⟨h,(mem_sdiff.mp m).2⟩)⟩
  have e := sparse_keep (G := G) (δ := τ-(Ω-η)) (η := τ-η) xp yq
    (fun x m => d.fromX.shrink a x (sdiff_subset m))
    (fun y m => d.fromY.shrink b y (sdiff_subset m))
  rw [card_remove s.left,card_remove s.right,c.side,c.other] at e
  linarith only [e,vacancies_nonneg G ((B \ P) \ (X \ P)) ((C \ Q) \ (Y \ Q))]

theorem Reversal.extra_sides (d : Reversal G B C τ Ω η X Y)
    (c : CutRange G B C τ Ω g t) (s : SparsePair G B C τ P Q) :
    (X \ P).card*(t+Ω-η-Q.card-(Y \ Q).card) ≤ vacancies G (B \ P) (C \ Q) ∧
      (Y \ Q).card*(g+η-P.card-(X \ P).card) ≤ vacancies G (B \ P) (C \ Q) := by
  have xp := sdiff_subset_sdiff d.left (Subset.refl P)
  have yq := sdiff_subset_sdiff d.right (Subset.refl Q)
  have a : (C \ Q) \ (Y \ Q) ⊆ C \ Y := by
    intro v hv
    obtain ⟨m,no⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,
      fun h => no (mem_sdiff.mpr ⟨h,(mem_sdiff.mp m).2⟩)⟩
  have b : (B \ P) \ (X \ P) ⊆ B \ X := by
    intro v hv
    obtain ⟨m,no⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,
      fun h => no (mem_sdiff.mpr ⟨h,(mem_sdiff.mp m).2⟩)⟩
  have l : SparseTo G (X \ P) ((C \ Q) \ (Y \ Q)) (τ-(Ω-η)) :=
    fun x m => d.fromX.shrink a x (sdiff_subset m)
  have h : SparseTo G (Y \ Q) ((B \ P) \ (X \ P)) (τ-η) :=
    fun y m => d.fromY.shrink b y (sdiff_subset m)
  have left := l.cost.trans ((vacancies_side (C := C \ Q) sdiff_subset).trans
    (vacancies_mono xp))
  have right := h.cost.trans ((vacancies_side (C := B \ P) sdiff_subset).trans
    (vacancies_mono yq))
  rw [card_remove yq,card_remove s.right,c.other] at left
  rw [card_remove xp,card_remove s.left,c.side,vacancies_swap] at right
  exact ⟨by linarith only [left],by linarith only [right]⟩

theorem union_amount (P X : Finset V) :
    ((P ∪ X).card:ℝ) = (P.card:ℝ)+(X \ P).card := by
  have e : (P ∪ X) \ P = X \ P := by
    ext u
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => ⟨h.1.resolve_left h.2,h.2⟩,fun h => ⟨.inr h.1,h.2⟩⟩
  have s := card_remove (show P ⊆ P ∪ X from subset_union_left)
  rw [e] at s
  linarith only [s]

theorem Reversal.merge (d : Reversal G B C τ Ω δ X₀ Y₀)
    (e : Reversal G B C τ Ω η X Y) (c : CutRange G B C τ Ω g t)
    (s : SparsePair G B C τ P Q) (xp : X₀ ⊆ P) (yq : Y₀ ⊆ Q)
    (sp : 2*(P.card:ℝ) ≤ g+δ) (sq : 2*(Q.card:ℝ) ≤ t+Ω-δ) :
    2*((P ∪ X).card:ℝ) < g+δ ∧ 2*((Q ∪ Y).card:ℝ) < t+Ω-δ := by
  have both := s.union e.sparse
  have h := d.cross c both (xp.trans subset_union_left) (yq.trans subset_union_left)
  rw [union_amount,union_amount Q Y] at h ⊢
  have uc : 2*((X \ P).card:ℝ) ≤ g+η := by
    have l : ((X \ P).card:ℝ) ≤ X.card := Nat.cast_le.mpr (card_le_card sdiff_subset)
    linarith only [l,e.smallX,c.side]
  have vd : 2*((Y \ Q).card:ℝ) ≤ t+Ω-η := by
    have l : ((Y \ Q).card:ℝ) ≤ Y.card := Nat.cast_le.mpr (card_le_card sdiff_subset)
    linarith only [l,e.smallY,c.other]
  have ip := d.hitX.trans (Nat.cast_le.mpr (card_le_card xp))
  have iz := d.hitY.trans (Nat.cast_le.mpr (card_le_card yq))
  obtain ⟨one,two⟩ := e.extra_sides c s
  exact no_full_crossing (c.gap d.low d.high) ip iz e.low e.high
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) sp sq uc vd (d.reserve c s xp yq)
    one two (e.additional c s) h

end Erdos917.Profile
