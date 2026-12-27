import Erdos917.DemandClique

/-!
# From prices of cliques to a bound for simultaneous demands

For a clique of order k the sum of the vertex costs must be
at least (k - 1) times the unit price. The empty clique is allowed.
-/

namespace Erdos917.Demand
open Finset SimpleGraph Concentration
open scoped Classical

variable {V : Type*} {F : SimpleGraph V} {W H K : Finset V} {w c : V → ℝ}
    {r h t d : ℝ}

theorem Peak.penalty (a : Peak F w H K) (sub : H ⊆ W)
    (cap : ∀ T ⊆ W, Complete F T → ∑ p ∈ T, w p ≤ r)
    (need : ∀ p ∈ H, t ≤ r-w p+((W.filter (F.Adj p)).card : ℝ))
    (size : h ≤ H.card) (slack : h+d ≤ t) :
    4*r*h ≤ 4*(∑ z ∈ W, (r-w z))+(K.card : ℝ)*(r-d)^2 := by
  have base := a.total sub cap
  have rest := mul_le_mul_of_nonneg_right size
    (sub_nonneg.mpr (cap K (a.sub.trans sub) a.clique))
  have step (p : V) (hp : p ∈ K) :
      (4*h)*w p ≤ 4*(((W.filter (F.Adj p)).card : ℝ)*w p)+(r-d)^2 := by
    have room : h+d ≤ r-w p+((W.filter (F.Adj p)).card : ℝ) :=
      slack.trans (need p (a.sub hp))
    linarith only [mul_le_mul_of_nonneg_right room (a.non p hp),
      sq_nonneg (2*w p+d-r)]
  have paid := sum_le_sum step
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul] at paid
  linarith only [base,paid,rest]

theorem priced_demand (sub : H ⊆ W)
    (cap : ∀ T ⊆ W, Complete F T → ∑ p ∈ T, (r-c p) ≤ r)
    (need : ∀ p ∈ H, t ≤ c p+((W.filter (F.Adj p)).card : ℝ))
    (size : h ≤ H.card) (slack : h+d ≤ t) :
    ∃ K ⊆ H, Complete F K ∧ (∀ z ∈ K, c z ≤ r) ∧
      4*r*h ≤ 4*(∑ z ∈ W, c z)+(K.card : ℝ)*(r-d)^2 := by
  obtain ⟨K,a⟩ := peak_exists F (fun z => r-c z) H
  refine ⟨K,a.sub,a.clique,fun z hz => sub_nonneg.mp (a.non z hz),?_⟩
  have h := a.penalty sub cap (by simpa only [sub_sub_cancel] using need) size slack
  simpa only [sub_sub_cancel] using h

end Erdos917.Demand
