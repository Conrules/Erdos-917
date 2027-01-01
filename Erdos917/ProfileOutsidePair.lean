import Erdos917.ProfileMaximalPair

/-!
# Every remaining vertex has sufficient degree on the other side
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

theorem SparsePair.add_left (s : SparsePair G B C τ P Q) (yb : y ∈ B)
    (low : ((hits G (C \ Q) y).card:ℝ) ≤ τ) :
    SparsePair G B C τ (insert y P) Q :=
  ⟨insert_subset yb s.left,s.right,s.toC.enlarge low,
    s.toB.shrink (sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _))⟩

theorem SparsePair.add_right (s : SparsePair G B C τ P Q) (zc : z ∈ C)
    (low : ((hits G (B \ P) z).card:ℝ) ≤ τ) :
    SparsePair G B C τ P (insert z Q) :=
  ⟨s.left,insert_subset zc s.right,
    s.toC.shrink (sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _)),s.toB.enlarge low⟩

theorem MaximalPair.outside_B (m : MaximalPair G B C τ Ω g t δ X Y P Q)
    (d : Reversal G B C τ Ω δ X Y) (c : CutRange G B C τ Ω g t) (yb : y ∈ B \ P) :
    τ < ((hits G (C \ Q) y).card:ℝ) := by
  by_contra! low
  have h := m.small
  obtain ⟨inB,notP⟩ := mem_sdiff.mp yb
  have sub := h.first.trans (subset_insert y P)
  have a := h.sparse.add_left inB low
  have size : 2*((insert y P).card:ℝ) < g+δ :=
    lt_of_not_ge fun e => not_lt.mpr ((d.cross c a sub h.second).mp e) h.sizeQ
  have b := m.optimal _ _ ⟨a,sub,h.second,size,h.sizeQ⟩
  rw [card_insert_of_notMem notP] at b
  omega

theorem MaximalPair.outside_C (m : MaximalPair G B C τ Ω g t δ X Y P Q)
    (d : Reversal G B C τ Ω δ X Y) (c : CutRange G B C τ Ω g t) (zc : z ∈ C \ Q) :
    τ < ((hits G (B \ P) z).card:ℝ) := by
  by_contra! low
  have h := m.small
  obtain ⟨inC,notQ⟩ := mem_sdiff.mp zc
  have sub := h.second.trans (subset_insert z Q)
  have a := h.sparse.add_right inC low
  have size : 2*((insert z Q).card:ℝ) < t+Ω-δ :=
    lt_of_not_ge fun e => not_lt.mpr ((d.cross c a h.first sub).mpr e) h.sizeP
  have b := m.optimal _ _ ⟨a,h.first,sub,h.sizeP,size⟩
  rw [card_insert_of_notMem notQ] at b
  omega

theorem MaximalPair.costs (m : MaximalPair G B C τ Ω g t δ X Y P Q)
    (d : Reversal G B C τ Ω δ X Y) (c : CutRange G B C τ Ω g t) :
    P.card*t ≤ vacancies G B C ∧ Q.card*g ≤ vacancies G B C ∧
    P.card*(t-Q.card)+Q.card*(g-P.card)+min (P.card:ℝ) Q.card*Ω ≤ vacancies G B C := by
  have h := m.small
  have a := d.price c h.sparse h.first h.second
  have pp := Nat.cast_nonneg (α := ℝ) P.card
  have pq := Nat.cast_nonneg (α := ℝ) Q.card
  have pe := sub_nonneg.mpr d.high
  refine ⟨?_,?_,?_⟩
  · linarith only [a,mul_nonneg pp pe,mul_nonneg pq (sub_nonneg.mpr h.sizeP.le)]
  · linarith only [a,mul_nonneg pq d.low,mul_nonneg pp (sub_nonneg.mpr h.sizeQ.le)]
  · linarith only [a,mul_le_mul_of_nonneg_right (min_le_left (P.card:ℝ) Q.card) pe,
      mul_le_mul_of_nonneg_right (min_le_right (P.card:ℝ) Q.card) d.low]

end Erdos917.Profile
