import Erdos917.RootedMatching

/-!
# The quarter bound for sequences with sub-square-root induced matchings
-/

namespace Erdos917.Rooted
open Finset SimpleGraph EdgeRows
open scoped Classical

open Filter

theorem small_matchings {G : ∀ n : ℕ, SimpleGraph (Fin n)} {m : ℕ → ℕ}
    (crit : ∀ᶠ n in atTop, EdgeCritical (G n) 5)
    (matchings : ∀ᶠ n in atTop, MatchingBound (G n) (m n))
    (small : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, (m n : ℝ)^2 ≤ δ*n)
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n in atTop, ((G n).edgeSet.ncard : ℝ) < (1/4+ε)*(n:ℝ)^2 := by
  obtain ⟨N,hn⟩ := exists_nat_gt (4/ε^3)
  filter_upwards [crit,matchings,small (ε^3/1860) (by positivity),
    eventually_ge_atTop N,eventually_gt_atTop 0] with n c b h big nz
  let : Nonempty (Fin n) := ⟨⟨0,nz⟩⟩
  have e : 4 < n*ε^3 :=
    (div_lt_iff₀ (by positivity : 0 < ε^3)).mp (hn.trans_le (Nat.cast_le.mpr big))
  have fit : 930*(m n:ℝ)^2+2 ≤ ε^3*Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    linarith only [h,e]
  have lim := matching_upper c le_rfl b pos fit
  rw [edgeFinset_card,Set.fintypeCard_eq_ncard,Fintype.card_fin] at lim
  exact lim.trans_lt (mul_lt_mul_of_pos_right (by linarith only [pos]) (by positivity))

end Erdos917.Rooted
