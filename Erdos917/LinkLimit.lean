import Erdos917.LinkPairPrice

/-!
# A quarter bound from local matching products on all but a negligible number of triangles
-/

namespace Erdos917.Avoiding
open Finset SimpleGraph EdgeRows Rooted
open scoped Classical

variable {ε : ℝ}

open Filter

/-- The subgraphs may omit a subquadratic number of edges. The two
exceptional sets of vertices may depend on the ordered triangle. -/
theorem local_products {A F : ∀ n : ℕ, SimpleGraph (Fin n)} {t : ℕ → ℕ}
    (crit : ∀ᶠ n in atTop, EdgeCritical (A n) 5)
    (sub : ∀ᶠ n in atTop, F n ≤ A n)
    (lost : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
      ((A n).edgeSet.ncard:ℝ) ≤ (F n).edgeSet.ncard + η*(n:ℝ)^2)
    (budget : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, (t n:ℝ) ≤ η*n)
    (few : ∀ ρ η : ℝ, 0 < ρ → 0 < η → ∀ᶠ n in atTop,
      exceptions (A n) (F n) (t n) (ρ*n) ≤ η*(n:ℝ)^3)
    (he : 0 < ε) :
    ∀ᶠ n in atTop, ((A n).edgeSet.ncard:ℝ) < (1/4+ε)*(n:ℝ)^2 := by
  let δ := ((ε/2)/18)^3/12
  have pos : 0 < δ := by unfold δ; positivity
  obtain ⟨N,hn⟩ := exists_nat_gt (1/δ)
  filter_upwards [crit,sub,lost (ε/2) (by positivity),budget δ pos,
    few (δ^2/169) (ε/4) (by positivity) (by positivity),eventually_ge_atTop N,
    eventually_gt_atTop 0] with n c le l b f big np
  have size : 1 < δ*n := by
    rw [mul_comm]
    exact (div_lt_iff₀ pos).mp (hn.trans_le (Nat.cast_le.mpr big))
  have ex : exceptions (A n) (F n) (t n) (δ^2*Fintype.card (Fin n)/169) <
      ε/2*(Fintype.card (Fin n):ℝ)^3 := by
    rw [Fintype.card_fin,show δ^2*(n:ℝ)/169 = δ^2/169*n by ring]
    exact f.trans_lt (mul_lt_mul_of_pos_right (by linarith only [he]) (by positivity))
  have bound := sparse_exceptions c le (ε:=ε/2) (by positivity) rfl
    (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin]) ex
  rw [edgeFinset_card,Set.fintypeCard_eq_ncard,Fintype.card_fin] at bound
  linarith only [l,bound]

end Erdos917.Avoiding
