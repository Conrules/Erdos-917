import Erdos917.DemandTriple

/-!
# Variable degree demands with shared and individual allowances

A group of vertices may fail to meet the prescribed demand.
Only the failures at a maximum weight clique matter. A common
allowance is multiplied by the clique weight, while an allowance
per vertex is multiplied by the order of this clique.
-/

namespace Erdos917.Demand
open Finset SimpleGraph Concentration
open scoped Classical

variable {V : Type*} {F : SimpleGraph V} {W H K : Finset V} {w c : V → ℝ}
    {r h t d L B : ℝ}

theorem Peak.allowance (a : Peak F w H K) (sub : H ⊆ W)
    (cap : ∀ T ⊆ W, Complete F T → ∑ p ∈ T, w p ≤ r)
    (need : ∀ p ∈ H, 0 ≤ w p →
      (t-(r-w p)-((W.filter (F.Adj p)).card : ℝ))*w p ≤ L*w p+B)
    (size : h ≤ H.card) (slack : h+d ≤ t) (non : 0 ≤ L) :
    4*r*h ≤ 4*((∑ z ∈ W, (r-w z))+L*r)+(K.card : ℝ)*((r-d)^2+4*B) := by
  have base := a.total sub cap
  have total := cap K (a.sub.trans sub) a.clique
  have rest := mul_le_mul_of_nonneg_right size (sub_nonneg.mpr total)
  have step (p : V) (hp : p ∈ K) :
      (4*h)*w p ≤ 4*(((W.filter (F.Adj p)).card : ℝ)*w p)+4*L*w p+((r-d)^2+4*B) := by
    linarith only [need p (a.sub hp) (a.non p hp),
      mul_le_mul_of_nonneg_right slack (a.non p hp), sq_nonneg (2*w p+d-r)]
  have paid := sum_le_sum step
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    sum_const,nsmul_eq_mul] at paid
  linarith only [base,paid,rest,mul_le_mul_of_nonneg_left total non]

theorem shared_demand (a : Prices F c W r r) (hr : 0 ≤ r)
    (sub : H ⊆ W)
    (need : ∀ p ∈ H, c p ≤ r →
      (t-c p-((W.filter (F.Adj p)).card : ℝ))*(r-c p) ≤ L*(r-c p)+B)
    (size : h ≤ H.card) (slack : h+d ≤ t) (non : 0 ≤ L) (pos : 0 ≤ B) :
    4*r*h ≤ 4*((∑ z ∈ W, c z)+L*r)+3*((r-d)^2+4*B) := by
  obtain ⟨K,z⟩ := peak_exists F (fun p => r-c p) H
  have val := z.allowance sub (fun _ inc cl => (clique_price a hr inc cl).2)
    (L := L) (B := B) (fun p hp hw => by
      simpa only [sub_sub_cancel] using need p hp (sub_nonneg.mp hw)) size slack non
  simp only [sub_sub_cancel] at val
  have n : (K.card : ℝ) ≤ 3 := by
    exact_mod_cast (clique_price a hr (z.sub.trans sub) z.clique).1
  exact val.trans (by gcongr)

end Erdos917.Demand