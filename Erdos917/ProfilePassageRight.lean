import Erdos917.ProfilePassage

/-!
# Many columns on the far side have only a few retained neighbors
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
  {c₁ c₂ c₃ : V → V} {e : V × V} {ρ ξ ℓ γ : ℝ}
  {j₀ : ℕ} {S₁ S₂ D₀ : Finset V} {w₀ : V}

theorem Passage.first_mass (h : Passage G A B C O R P Q D q β r d k p y z) :
    A.card*q+k+((A.card:ℝ)-(hits G A z).card) < ((hits G P z).card:ℝ) := by
  have a : ((hits G (B \ P) z).card:ℝ) ≤ r := Nat.cast_le.mpr h.small
  have c := h.strong.flip.deg_B h.column
  rw [Nat.cast_add] at c
  linarith only [a,c,hits_partition G z h.pair.left]

theorem Passage.left_excess (h : Passage G A B C O R P Q D q β r d k p y z) :
    ((hits G P z \ lowColumns G P (C \ Q) r).card:ℝ) ≤ A.card*q := by
  apply h.tests.column_bound (h.tested (sdiff_subset (hits_sub h.first))) (four_size _ _ _ _)
    h.rows h.many
  · exact (sdiff_subset.trans hits_sub).trans (h.pair.left.trans subset_union_left)
  · exact fun _ xm _ um => h.refuse_left xm um

theorem Passage.pick (h : Passage G A B C O R P Q D q β r d k p y z) :
    ∃ b ∈ hits G P z, b ∈ lowColumns G P (C \ Q) r := by
  by_contra! none
  have eq : hits G P z \ lowColumns G P (C \ Q) r = hits G P z :=
    sdiff_eq_self_of_disjoint (disjoint_left.mpr none)
  have h₁ := h.left_excess
  rw [eq] at h₁
  linarith only [h₁,h.first_mass,hits_le G A z,Nat.cast_nonneg (α := ℝ) k]

theorem Passage.right_excess (h : Passage G A B C O R P Q D q β r d k p y z) (bm : b ∈ hits G P z) :
    (hits G Q b \ lowColumns G Q (B \ P) r).card ≤ r := by
  by_contra! big
  have bb := h.pair.left (hits_sub bm)
  obtain ⟨u,um,few⟩ := h.tests.small_fiber (D := D) (h.tested bb) (four_size _ _ _ _)
    ((sdiff_subset.trans hits_sub).trans (h.pair.right.trans subset_union_right)) big
    (fun x xm v vm => by
      obtain ⟨inQ,out⟩ := mem_sdiff.mp vm
      exact h.refuse_right bm xm (h.pair.right (hits_sub inQ)) (hits_iff.mp inQ).2
        (low_large (hits_sub inQ) out))
  have a := h.tests.parts.exceptional_degree h.pair (hits_sub (sdiff_subset um))
  have e : ((D ∩ hits G A u).card:ℝ) ≤ r := Nat.cast_le.mpr few
  linarith only [h.large,e,a,meet_size (W := hits G A u) h.rows hits_sub,
    Nat.cast_nonneg (α := ℝ) r]

theorem Passage.right_mass (h : Passage G A B C O R P Q D q β r d k p y z) :
    A.card*q+k < ((lowColumns G Q (B \ P) r).card:ℝ)+r := by
  obtain ⟨b,bm,low⟩ := h.pick
  have c := h.strong.deg_B (h.pair.left (hits_sub bm))
  rw [Nat.cast_add] at c
  have a := low_sparse G P (C \ Q) r b low
  have t := h.right_excess bm
  have e : ((hits G Q b).card:ℝ) ≤ (lowColumns G Q (B \ P) r).card + (r:ℝ) := by
    have s : hits G Q b ⊆ lowColumns G Q (B \ P) r ∪
        (hits G Q b \ lowColumns G Q (B \ P) r) := by
      intro u um
      by_cases ok : u ∈ lowColumns G Q (B \ P) r
      · exact mem_union_left _ ok
      · exact mem_union_right _ (mem_sdiff.mpr ⟨um,ok⟩)
    exact_mod_cast (card_le_card s).trans ((card_union_le _ _).trans (Nat.add_le_add_left t _))
  linarith only [a,c,hits_le G A b,hits_partition G b h.pair.right,e]

end Erdos917.Profile
