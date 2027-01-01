import Erdos917.ProfileSinglePrice

/-!
# Combining two smaller prices at the full first cutoff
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

theorem SideTest.dual_payment (h : SideTest G A B C O R P Q q β r d j₀ k h₀) (pr : p ∈ R)
    (pos : 0 < sidePrice G A B P q (A.card*β) p)
    (opp : 0 < sidePrice G A C Q q (A.card*β) p) :
    firstPrice G A (A.card*β) p + sidePrice G A B P q (A.card*β) p +
      sidePrice G A C Q q (A.card*β) p ≤ expense G A B C q p := by
  obtain ⟨⟨y,ym,_⟩,one,_⟩ := side_high pos
  obtain ⟨⟨z,zm,_⟩,two,_⟩ := side_high opp
  by_cases am : (hits G A p).Nonempty
  · obtain ⟨a,am⟩ := am
    have low : A.card*β+3*(A.card:ℝ)*q ≤ A.card := by
      linarith only [mul_le_mul_of_nonneg_left h.large h.spine.strong.pos.le]
    exact le_trans (add_le_add (add_le_add (first_le _ _ _ _) (side_le _ _ _ _ _ _ _))
      (side_le _ _ _ _ _ _ _)) (h.alt.pay_accepted h.spine.probe h.anchors
        h.cross pr am ym zm low)
  · obtain ⟨f,uz⟩ := first_price_zero am (A.card*β)
    have aq := mul_pos h.spine.strong.pos h.spine.strong.q0
    linarith only [h.side,h.other,one,two,hits_le G P p,hits_le G Q p,
      hits_partition G p h.pair.left,hits_partition G p h.pair.right,
      expense_bound G A B C q p,f,uz,aq]

theorem SpineTests.full_first (s : SpineTests G A B C O R q β r d j₀ k h₀)
    (pr : p ∈ R) (order : β ≤ 1-β) (budget : d*(B.card+C.card) ≤ r*r*r) :
    firstPrice G A (A.card*β) p ≤ expense G A B C q p := by
  by_cases am : (hits G A p).Nonempty
  · obtain ⟨a,am⟩ := am
    have small : ((hits G B p).card:ℝ)+(hits G C p).card ≤ B.card := by
      exact_mod_cast s.small_sum (s.tested order budget) pr am
    exact (first_le G A (A.card*β) p).trans (max_le (expense_nonneg _ _ _ _ _ _)
      (by linarith only [small,s.strong.side,expense_bound G A B C q p]))
  · rw [(first_price_zero am (A.card*β)).1]
    exact expense_nonneg _ _ _ _ _ _

/-- The exceptional subsets and the first cutoff stay fixed in all four cases. -/
theorem SideTest.payment (h : SideTest G A B C O R P Q q β r d j₀ k h₀)
    (h' : SideTest G A C B O R Q P q (1-β) r d j₀ k h₀)
    (order : β ≤ 1-β) (budget : d*(B.card+C.card) ≤ r*r*r) (pr : p ∈ R) :
    firstPrice G A (A.card*β) p + sidePrice G A B P q (A.card*β) p +
      sidePrice G A C Q q (A.card*β) p ≤ expense G A B C q p + 2*r := by
  have r0 : (0:ℝ) ≤ r := by positivity
  have half := mul_le_mul_of_nonneg_left order h.spine.strong.pos.le
  have both : A.card*β+(P.card:ℝ)+Q.card ≤ A.card+A.card*q := by
    linarith only [half,h.half,h'.half]
  have low : A.card*β+2*(A.card:ℝ)*q ≤ A.card := by
    linarith only [mul_le_mul_of_nonneg_left h.large h.spine.strong.pos.le,
      mul_pos h.spine.strong.pos h.spine.strong.q0]
  rcases lt_or_ge 0 (sidePrice G A B P q (A.card*β) p) with bpos|bz
  · rcases lt_or_ge 0 (sidePrice G A C Q q (A.card*β) p) with cpos|cz
    · linarith only [h.dual_payment pr bpos cpos,r0]
    · exact le_trans (add_le_of_nonpos_right cz)
        (h.single_payment pr bpos low (by linarith only [h.side]) both)
  · rcases lt_or_ge 0 (sidePrice G A C Q q (A.card*β) p) with cpos|cz
    · have pay := h'.single_payment pr cpos low (by linarith only [half,h.other])
        (by linarith only [both])
      rw [expense_flip] at pay
      linarith only [pay,bz]
    · linarith only [h.spine.full_first pr order budget,bz,cz,r0]

end Erdos917.Profile
