import Erdos917.PairPriceLeak
import Erdos917.PriceDemand

/-!
# The degree and cost constraints for paired witnesses

Each demand can be reduced by the number of common neighbors of its
two endpoints. A single reserve pays for all reductions, even when
different vertices have the same set of common neighbors.
-/

namespace Erdos917.Demand
open SimpleGraph Finset Concentration
open scoped Classical

variable {V : Type*} {F : SimpleGraph V} {c : V → ℝ} {W H : Finset V}
    {h d t r k R T : ℝ}

theorem pooled_demand (a : Prices F c W r r) (hr : 0 ≤ r)
    (sub : H ⊆ W) (size : h ≤ H.card) (slack : h+d ≤ t)
    (hd : 0 ≤ R) (hk : 0 ≤ k) (top : k ≤ 3) (fit : 3*r ≤ k*(3*T-2*r))
    (rows : ∀ p ∈ H, ∃ C : ℝ, 0 ≤ C ∧ C*(T-c p) ≤ R ∧
      t ≤ c p+((W.filter (F.Adj p)).card : ℝ)+C) :
    4*r*h ≤ 4*((∑ z ∈ W, c z)+k*R)+3*(r-d)^2 := by
  obtain ⟨L,B,nl,nb,bill,split⟩ := split_allowance hr hd hk top fit
  have need (p : V) (hp : p ∈ H) (cap : c p ≤ r) :
      (t-c p-((W.filter (F.Adj p)).card : ℝ))*(r-c p) ≤ L*(r-c p)+B := by
    obtain ⟨C,nc,buy,deg⟩ := rows p hp
    have u := sub_nonneg.mpr cap
    have price := split (r-c p) C u (sub_le_self _ (a.non p (sub hp))) nc
      (by rwa [show T-r+(r-c p) = T-c p by ring])
    exact (mul_le_mul_of_nonneg_right (by linarith only [deg]) u).trans price
  linarith only [shared_demand a hr sub need size slack nl nb, bill]

end Erdos917.Demand