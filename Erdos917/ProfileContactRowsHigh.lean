import Erdos917.ProfileHighContact

/-!
# Enough common rows for a fixed path through the contact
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

theorem HighContact.left (h : HighContact G A B C O R P Q q β r d k p y) :
    (A.card:ℝ)*(1-β)+((hits G C p).card:ℝ)+(r+k:ℕ) < ((hits G A y).card:ℝ) := by
  have yb := hits_mono (C := B) sdiff_subset h.first
  have e : hits G C y ∩ hits G C p = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro u m
    obtain ⟨uy,up⟩ := mem_inter.mp m
    exact h.separate yb up (hits_iff.mp uy).2.symm
  have t := meet_size (B := C) (U := hits G C y) (W := hits G C p) hits_sub hits_sub
  rw [e,card_empty,Nat.cast_zero] at t
  linarith only [t,h.strong.deg_B (hits_sub yb),h.strong.other]

theorem HighContact.right (h : HighContact G A B C O R P Q q β r d k p y)
    (zm : z ∈ hits G C p) (low : (hits G (B \ P) z).card ≤ r) :
    (A.card:ℝ)*(1+q)+((hits G P p).card:ℝ)+k < ((hits G A z).card:ℝ)+P.card := by
  have e : hits G P z ∩ hits G P p = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro b m
    obtain ⟨bz,bp⟩ := mem_inter.mp m
    exact h.separate (hits_mono h.pair.left bp) zm (hits_iff.mp bz).2
  have t := meet_size (B := P) (U := hits G P z) (W := hits G P p) hits_sub hits_sub
  rw [e,card_empty,Nat.cast_zero] at t
  have f : ((hits G (B \ P) z).card:ℝ) ≤ r := Nat.cast_le.mpr low
  have d₀ := h.strong.flip.deg_B (hits_sub zm)
  rw [Nat.cast_add] at d₀
  linarith only [t,f,d₀,hits_partition G z h.pair.left]

theorem HighContact.path (h : HighContact G A B C O R P Q q β r d k p y)
    (half : 2*(P.card:ℝ) ≤ A.card*(1-β)+A.card*q) :
    ∃ z D, Passage G A B C O R P Q D q β r d k p y z ∧
      A.card*(1-β)+A.card*q ≤ (P.card:ℝ)+D.card := by
  obtain ⟨z,zm,low⟩ := h.pick
  let D := (hits G A y ∩ hits G A p) ∩ hits G A z
  have a := meet_size (B := A) (U := hits G A y) (W := hits G A p) hits_sub hits_sub
  have b := meet_size (B := A) (U := hits G A y ∩ hits G A p) (W := hits G A z)
    (inter_subset_left.trans hits_sub) hits_sub
  have first := h.left
  rw [Nat.cast_add] at first
  have count : A.card*(1-β)+A.card*q+r < (P.card:ℝ)+D.card := by
    unfold D
    linarith only [a,b,first,h.right zm low,h.excess,Nat.cast_nonneg (α := ℝ) k]
  refine ⟨z,D,⟨h.tests,h.strong,h.alt,h.pair,h.kept,h.first,?_,low,
    inter_subset_left.trans inter_subset_left,inter_subset_left.trans inter_subset_right,
    inter_subset_right,?_⟩,?_⟩
  · exact hits_iff.mpr ⟨h.cover zm,(hits_iff.mp zm).2⟩
  · linarith only [half,count]
  · linarith only [count,Nat.cast_nonneg (α := ℝ) r]

end Erdos917.Profile
