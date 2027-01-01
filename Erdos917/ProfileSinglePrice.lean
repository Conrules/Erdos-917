import Erdos917.ProfileAcceptedPrice
import Erdos917.ProfileContactSum
import Erdos917.ProfileUnrestricted

/-!
# Payment when exactly one smaller price is positive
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

theorem SideTest.above_charge (h : SideTest G A B C O R P Q q β r d j₀ k h₀)
    (pr : p ∈ R) (ym : y ∈ hits G (B \ P) p)
    (high : (A.card:ℝ)+r < ((hits G A p).card:ℝ)+(hits G A y).card)
    (pos : 0 < sidePrice G A B P q τ p) :
    sidePrice G A B P q τ p ≤ expense G A B C q p+2*r := by
  have r0 : (0:ℝ) ≤ r := by positivity
  have ev := expense_bound G A B C q p
  obtain ⟨_,one,two⟩ := side_high pos
  by_cases many : r < (hits G C p).card
  · linarith only [h.high_degree pr ym high many, one, hits_partition G p h.pair.left, ev, r0]
  by_cases cm : (hits G C p).Nonempty
  · obtain ⟨z,zm⟩ := cm
    have few : ((hits G C p).card:ℝ) ≤ r := by exact_mod_cast le_of_not_gt many
    have sub : ((hits G P p).card:ℝ) ≤ (hits G B p).card := by
      exact_mod_cast card_le_card (hits_mono (G := G) (v := p) h.pair.left)
    linarith only [h.spine.swap.contact_cap pr zm,sub,few,ev,one,hits_partition G p h.pair.left]
  · linarith only [ev,two,r0,(first_price_zero cm τ).2]

theorem SideTest.single_payment (h : SideTest G A B C O R P Q q β r d j₀ k h₀)
    (pr : p ∈ R) (pos : 0 < sidePrice G A B P q τ p)
    (low : τ+2*(A.card:ℝ)*q ≤ A.card)
    (size : τ+A.card*q+P.card ≤ A.card)
    (both : τ+(P.card:ℝ)+Q.card ≤ A.card+A.card*q) :
    firstPrice G A τ p + sidePrice G A B P q τ p ≤ expense G A B C q p + 2*r := by
  obtain ⟨⟨y,ym,cost⟩,one,_⟩ := side_high pos
  have r0 : (0:ℝ) ≤ r := by positivity
  have ev := expense_bound G A B C q p
  have eq := hits_partition G p h.pair.left
  by_cases am : (hits G A p).Nonempty
  · obtain ⟨a,am⟩ := am
    have f := first_le G A τ p
    by_cases cheap : ((hits G A p).card:ℝ) ≤ τ+r
    · have v := h.alt.swap.single_bound h.pair.left h.spine.probe.swap pr am ym
        (M := (A.card:ℝ)-τ) (by linarith only [low]) (by linarith only [size])
        (by linarith only [both])
      have bound := f.trans (max_le (show (0:ℝ) ≤ τ+r-(hits G A p).card by
        linarith only [cheap]) (by linarith only [r0]))
      linarith only [bound,r0,one,ev,v,eq]
    · have high : (A.card:ℝ)+r < ((hits G A p).card:ℝ)+(hits G A y).card := by
        linarith only [cheap,cost]
      rw [max_eq_left (by linarith only [cheap,r0])] at f
      linarith only [f,h.above_charge pr ym high pos]
  · obtain ⟨f,zero⟩ := first_price_zero am τ
    linarith only [r0,f,zero,one,ev,eq,hits_le G C p,hits_le G P p,
      h.spine.probe.parts.other,h.side]

end Erdos917.Profile
