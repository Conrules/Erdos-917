import Erdos917.ProfileThirdChoice

/-!
# Summing the three prices with the exception cost counted once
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
  {c₁ c₂ c₃ : V → V} {e : ℕ} {ε : ℝ} {ρ ξ ℓ γ : ℝ}
  {j₀ : ℕ} {S₁ S₂ D₀ : Finset V} {w₀ : V}
  {i₀ h₀ : ℕ} {t₁ : ℝ}

noncomputable def thirdPrice (G : SimpleGraph V) (A B C P Q : Finset V)
    (q β : ℝ) (p : V) :=
  firstPrice G A (A.card*β) p + sidePrice G A B P q (A.card*β) p +
    sidePrice G A C Q q (A.card*β) p

theorem side_ceiling (G : SimpleGraph V) (A B P : Finset V) (p : V)
    (pos : 0 ≤ q) (τ : ℝ) : sidePrice G A B P q τ p ≤ A.card*q :=
  (side_le _ _ _ _ _ _ _).trans (max_le (by positivity) (sub_le_self _ (by positivity)))

theorem Parts.third_ceiling (s : Parts G A B C O q β e)
    (ratio : 3*q ≤ β) (order : β ≤ 1-β) (P Q : Finset V) (p : V) :
    thirdPrice G A B C P Q q β p ≤ A.card := by
  have a : firstPrice G A (A.card*β) p ≤ A.card*β :=
    (first_le _ _ _ _).trans (max_le (mul_nonneg s.pos.le (s.q0.le.trans s.le))
      (sub_le_self _ (by positivity)))
  have b : β+2*q ≤ 1 := by linarith only [order,ratio,s.q0]
  unfold thirdPrice
  linarith only [a,side_ceiling G A B P p s.q0.le (A.card*β),
    side_ceiling G A C Q p s.q0.le (A.card*β),mul_le_mul_of_nonneg_left b s.pos.le]

theorem SideTest.total (h : SideTest G A B C O R P Q q β r d j₀ k h₀)
    (h' : SideTest G A C B O R Q P q (1-β) r d j₀ k h₀)
    (order : β ≤ 1-β) (ratio : 3*q ≤ β) (budget : d*(B.card+C.card) ≤ r*r*r) :
    (∑ p ∈ O, thirdPrice G A B C P Q q β p) ≤
      (∑ p ∈ O, expense G A B C q p)+O.card*(2*(r:ℝ))+(O \ R).card*(A.card:ℝ) := by
  have each : ∀ p ∈ O, thirdPrice G A B C P Q q β p ≤
      expense G A B C q p+2*r+(if p ∈ R then 0 else (A.card:ℝ)) := by
    intro p _
    by_cases hp : p ∈ R
    · rw [if_pos hp,add_zero]
      exact h.payment h' order budget hp
    · rw [if_neg hp]
      exact (h.spine.strong.third_ceiling ratio order P Q p).trans
        (le_add_of_nonneg_left (add_nonneg (expense_nonneg _ _ _ _ _ _) (by positivity)))
  have eq : (∑ p ∈ O, if p ∈ R then (0:ℝ) else A.card) =
      (O \ R).card*(A.card:ℝ) := by
    rw [← show O.filter (fun x => x ∉ R) = O \ R by ext; simp,
      ← nsmul_eq_mul,← sum_const,sum_filter]
    simp only [ite_not]
  have tot := sum_le_sum each
  rw [sum_add_distrib,eq,sum_add_distrib,sum_const,nsmul_eq_mul] at tot
  exact tot

end Erdos917.Profile
