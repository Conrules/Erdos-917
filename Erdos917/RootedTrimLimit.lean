import Erdos917.RootedTrimBound

/-!
# The asymptotic quarter bound after sublinear exceptional sets on the links
-/

namespace Erdos917.Rooted
open Finset SimpleGraph EdgeRows
open scoped Classical

open Filter

theorem small_trimmed_pairs {A : ∀ n : ℕ, SimpleGraph (Fin n)} {p t : ℕ → ℕ}
    (crit : ∀ᶠ n in atTop, EdgeCritical (A n) 5)
    (pairs : ∀ᶠ n in atTop, TrimPairBound (A n) (A n) (t n) (p n))
    (few : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, (t n : ℝ) ≤ δ*n)
    (small : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, (p n : ℝ)^2 ≤ δ*n)
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n in atTop, ((A n).edgeSet.ncard : ℝ) < (1/4+ε)*(n:ℝ)^2 := by
  obtain ⟨N,hn⟩ := exists_nat_gt (36/(ε/2)^3)
  filter_upwards [crit,pairs,few (ε/4) (by positivity),small ((ε/2)^3/576) (by positivity),
    eventually_ge_atTop N,eventually_gt_atTop 0] with n c b l h big nz
  have e : 36 < n*(ε/2)^3 :=
    (div_lt_iff₀ (by positivity : 0 < (ε/2)^3)).mp (hn.trans_le (Nat.cast_le.mpr big))
  have np : 0 < Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  have budget : (t n:ℝ) ≤ ε*Fintype.card (Fin n)/4 := by
    rw [Fintype.card_fin]
    linarith only [l]
  have fit : (12*(p n:ℝ)+3)^2 ≤ (ε/2)^3*Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    linarith only [h,e,sq_nonneg (12*(p n:ℝ)-3)]
  have lim := trimmed_upper c le_rfl pos np budget fit b
  rwa [edgeFinset_card,Set.fintypeCard_eq_ncard,Fintype.card_fin] at lim

end Erdos917.Rooted
