import Erdos917.ProfilePassageLimit
import Erdos917.ProfileContactRowsHigh

/-!
# A payment criterion for a contact above the first cutoff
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
  {i₀ h₀ : ℕ} {t₁ : ℝ}

theorem HighContact.impossible (h : HighContact G A B C O R P Q q β r d k p y)
    (cross : ∀ c ∈ C \ Q, A.card*q < ((hits G (B \ P) c).card:ℝ))
    (half : 2*(P.card:ℝ) ≤ A.card*(1-β)+A.card*q)
    (side : (P.card:ℝ)+A.card*q ≤ A.card*(1-β))
    (other : (Q.card:ℝ)+A.card*q ≤ A.card*β)
    (large : 3*q ≤ 1-β)
    (sum : (P.card:ℝ)+2*(Q.card:ℝ) ≤ A.card)
    (trace : 2*(r:ℝ) ≤ A.card*q) (margin : 4*r ≤ k)
    (few : vacancies G B C ≤ (A.card:ℝ)^2*q+A.card*q*k/4) : False := by
  obtain ⟨z,D,u,w⟩ := h.path half
  exact not_le.mpr (u.above cross w side other large sum trace margin) few

/-- The two smaller parts can be in either order. -/
structure SideTest (G : SimpleGraph V) (A B C O R P Q : Finset V)
    (q β : ℝ) (r d j₀ k h₀ : ℕ) : Prop where
  spine : SpineTests G A B C O R q β r d j₀ k h₀
  alt : TwoSides G A (B \ P) (C \ Q) r
  anchors : Anchors G A (B \ P) (C \ Q) r
  pair : SparsePair G B C (A.card*q) P Q
  cross : ∀ c ∈ C \ Q, A.card*q < ((hits G (B \ P) c).card:ℝ)
  half : 2*(P.card:ℝ) ≤ A.card*(1-β)+A.card*q
  side : (P.card:ℝ)+A.card*q ≤ A.card*(1-β)
  other : (Q.card:ℝ)+A.card*q ≤ A.card*β
  large : 3*q ≤ 1-β
  sum : (P.card:ℝ)+2*(Q.card:ℝ) ≤ A.card
  cap : 2*(P.card:ℝ)+Q.card ≤ A.card
  trace : 2*(r:ℝ) ≤ A.card*q
  margin : 4*r ≤ k

theorem SideTest.hidden (h : SideTest G A B C O R P Q q β r d j₀ k h₀)
    (pr : p ∈ R) (ym : y ∈ hits G (B \ P) p)
    (high : (A.card:ℝ)+r < ((hits G A p).card:ℝ)+(hits G A y).card) :
    hits G C p ⊆ Q := by
  intro z zm
  by_contra out
  have m : z ∈ hits G (C \ Q) p :=
    hits_iff.mpr ⟨mem_sdiff.mpr ⟨hits_sub zm,out⟩,(hits_iff.mp zm).2⟩
  exact not_le.mpr high (h.anchors.single_cap h.spine.probe sdiff_subset pr ym zm
    (h.cross z (hits_sub m)))

theorem SideTest.high_degree (h : SideTest G A B C O R P Q q β r d j₀ k h₀)
    (pr : p ∈ R) (ym : y ∈ hits G (B \ P) p)
    (high : (A.card:ℝ)+r < ((hits G A p).card:ℝ)+(hits G A y).card)
    (many : r < (hits G C p).card) :
    ((hits G A p).card:ℝ)+(hits G P p).card+(hits G C p).card ≤ A.card := by
  by_contra! over
  have c := h.hidden pr ym high
  have a : ((hits G C p).card:ℝ) ≤ Q.card := Nat.cast_le.mpr (card_le_card c)
  have large : (P.card:ℝ) ≤ (hits G A p).card := by
    linarith only [over,h.cap,a,hits_le G P p]
  have u : HighContact G A B C O R P Q q β r d k p y :=
    ⟨h.spine.probe,h.spine.strong,h.alt,h.pair,pr,ym,c,many,large,over⟩
  apply u.impossible h.cross h.half h.side h.other h.large h.sum h.trace h.margin
  exact h.spine.small.trans (le_add_of_nonneg_right (by
    have e := h.spine.probe.parts.pos
    have f := h.spine.probe.parts.q0
    positivity))

end Erdos917.Profile
