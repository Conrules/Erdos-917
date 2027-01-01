import Erdos917.ProfilePassage

/-!
# An excess at a retained contact forces a low column on the other side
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

/-- Putative excess in the single payment test. -/
structure HighContact (G : SimpleGraph V) (A B C O R P Q : Finset V)
    (q β : ℝ) (r d k : ℕ) (p y : V) : Prop where
  tests : Probe G A B C O R q β r d
  strong : Parts G A B C O q β (r+k)
  alt : TwoSides G A (B \ P) (C \ Q) r
  pair : SparsePair G B C (A.card*q) P Q
  kept : p ∈ R
  first : y ∈ hits G (B \ P) p
  cover : hits G C p ⊆ Q
  many : r < (hits G C p).card
  high : (P.card:ℝ) ≤ (hits G A p).card
  excess : (A.card:ℝ) < ((hits G A p).card:ℝ)+(hits G P p).card+(hits G C p).card

theorem HighContact.visible (h : HighContact G A B C O R P Q q β r d k p y) (zm : z ∈ hits G C p) :
    (A.card:ℝ)+r < ((hits G A z).card:ℝ)+(hits G A p).card := by
  linarith only [h.tests.parts.exceptional_degree h.pair (h.cover zm),h.high]

theorem HighContact.separate (h : HighContact G A B C O R P Q q β r d k p y) (bm : b ∈ hits G B p)
    (zm : z ∈ hits G C p) : ¬G.Adj b z := by
  intro bz
  have a := h.tests.triangle h.kept bm zm bz
  have m : ((hits G A p ∩ hits G A z).card:ℝ) ≤ r := Nat.cast_le.mpr a
  linarith only [m,h.visible zm,meet_size (B := A) (U := hits G A p)
    (W := hits G A z) hits_sub hits_sub]

theorem HighContact.pick (h : HighContact G A B C O R P Q q β r d k p y) :
    ∃ z ∈ hits G C p, (hits G (B \ P) z).card ≤ r := by
  have yb : y ∈ B := sdiff_subset (hits_sub h.first)
  have sub : ({p,y,y,y} : Finset V) ⊆ R := by
    simp [insert_subset_iff,h.kept,h.tests.in_B yb]
  obtain ⟨z,zm,x,xm,f,c,t⟩ := h.tests.swap.test_B.sample_col sub (four_size _ _ _ _)
    h.tests.small hits_sub h.many (fun z => hits G A y ∩ hits G A z)
    (fun _ m => ⟨inter_subset_right,h.tests.parts.common_A yb (hits_sub m)⟩)
  have xa : x ∈ A := hits_sub (mem_inter.mp xm).1
  have v := h.tests.parts.flip.in_view h.tests.crit xa (hits_sub zm) c
  have ep := v.shared_color (h.visible zm) (hits_iff.mp zm).2.symm (t p (by simp))
  have ey := v.fixed_one ep (hits_iff.mp h.first).2 (hits_iff.mp (mem_inter.mp xm).1).2.symm
    (t y (by simp))
  have a := (h.alt.order xa c).resolve_right (fun hz => hz.1 y (hits_sub h.first) ey)
  refine ⟨z,zm,?_⟩
  by_contra! high
  obtain ⟨u,m,e⟩ := v.sees_third (B := C) (W := B \ P) sdiff_subset (Nat.cast_lt.mpr high)
  exact a.1 u m e

end Erdos917.Profile
