import Erdos917.ProfileFund
import Erdos917.ProfileRetain

/-!
# Two-sided payments on all eligible edges of the larger pair of parts
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph ColumnElim

variable {V : Type*} {G : SimpleGraph V} {A B C O : Finset V}
  {r μ k h l α β σ H H₁ K D : ℕ} {a : A} {b : B}
  {M : B → Finset A} {u : B → ℕ} {v w : B → A → ℕ} {p : A → ℕ}

variable [Fintype V] {q θ : ℝ} {t : ℕ}

theorem Parts.regular_price (s : Parts G A B C O q θ r)
    (crit : EdgeCritical G 5) (bound : 5*t+1 ≤ r)
    (half : θ ≤ 1-θ) (cost : vacancies G B C ≤ (A.card:ℝ)^2*q*θ)
    (b : B) (a : A) (ha : a ∈ retain G A B t b) :
    Priced G A B O r b a := by
  obtain ⟨e,h,g⟩ := mem_filter.mp ha
  exact s.priced_all crit (near_iff.mp e) bound h g half cost

theorem Parts.reverse_price (s : Parts G A B C O q θ r)
    (crit : EdgeCritical G 5) (bound : 5*t+1 ≤ r)
    (half : θ ≤ 1-θ) (cost : vacancies G B C ≤ (A.card:ℝ)^2*q*θ)
    (a : A) (b : B) (hb : b ∈ retain G B A t a) :
    Priced G B A O r a b := by
  obtain ⟨e,h,g⟩ := mem_filter.mp hb
  exact (s.priced_all crit (a := a) (b := b) (near_iff.mp e).symm bound g h half cost).reverse

/-- No list, deletion coloring or bridge certificate needs to be supplied.
The set of retained entries is defined by the two frequency tests. -/
theorem Parts.fund_regular (s : Parts G A B C O q θ r)
    (crit : EdgeCritical G 5) (low : MatchingBound G μ) (bound : 5*t+1 ≤ r)
    (half : θ ≤ 1-θ) (cost : vacancies G B C ≤ (A.card:ℝ)^2*q*θ)
    (lim : ∀ x, p x ≤ H) (maxw : ∀ y x, w y x ≤ H₁)
    (cap : ∀ y x, (v y x)^2 ≤ K)
    (row : ∀ x, p x * missedWeight (adjCols G A B) u x ≤ D)
    (paid : ∀ y, ∀ x ∈ retain G A B t y, (v y x)^2 ≤ σ * request G B β r x.val)
    (hh : 1 ≤ h) (hl : 1 ≤ l) (k : ℕ)
    (slope : ∀ y, ∀ x ∈ retain G A B t y, w y x + (u y)^2 + (v y x)^2*(l+1) ≤ 2*u y*v y x*l) (α : ℕ) :
    (h-1) * ((k-1) * (∑ y, ∑ x ∈ retain G A B t y, request G A α r y.val * (p x * w y x))) ≤
      α*((h-1) * (H*(B.card*((k-1)*(2*k*(30*μ))*H₁)))) +
      k * ((h-1) * l * (fund G A O α * D) +
        α*(tollRow l h (30*μ) K (σ * fund G B O β) * (∑ x, p x))) := by
  exact fund_bound crit low (s.regular_price crit bound half cost)
    lim maxw cap row paid hh hl k slope α

end Erdos917.Profile
