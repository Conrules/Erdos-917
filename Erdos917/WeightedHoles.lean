import Erdos917.DemandClique

/-!
# The square of the total clique-constrained weight is paid for by missing pairs
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

open Concentration Demand

variable {V : Type*} {F : SimpleGraph V} {X : Finset V} {v : V → ℝ} {R : ℝ}

/-- A weighted form of the degree bound from a maximum clique.
Weights used to select that clique may have either sign. -/
theorem weighted_complement (F : SimpleGraph V) (X : Finset V) (w : V → ℝ) :
    ∃ K ⊆ X, Complete F K ∧
      (∑ x ∈ X, w x) ≤ ∑ x ∈ K, (lackIn F X x:ℝ)*w x := by
  obtain ⟨K,pk⟩ := peak_exists F w X
  refine ⟨K,pk.sub,pk.clique,?_⟩
  have top := pk.total (Subset.refl X) pk.best
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at top
  have cnt (x) (_ : x ∈ K) :
      (lackIn F X x:ℝ)*w x = X.card*w x-((X.filter (F.Adj x)).card:ℝ)*w x := by
    have n : ((X.filter (F.Adj x)).card:ℝ)+lackIn F X x = X.card := by
      exact_mod_cast card_filter_add_card_filter_not (s:=X) (F.Adj x)
    rw [← n,add_mul]
    ring
  rw [sum_congr rfl cnt,sum_sub_distrib,← mul_sum]
  linarith only [top]

theorem weighted_holes (non : ∀ x ∈ X, 0 ≤ v x)
    (cap : ∀ K ⊆ X, Complete F K → ∑ x ∈ K, v x ≤ 1) (R : ℝ) :
    2*R*(∑ x ∈ X, v x)-R^2 ≤ ∑ x ∈ X, (lackIn F X x:ℝ)*v x := by
  let w (x) := 2*R*v x-(lackIn F X x:ℝ)*v x
  obtain ⟨K,sub,cl,h⟩ := weighted_complement F X w
  have top (x) (hx : x ∈ K) : (lackIn F X x:ℝ)*w x ≤ R^2*v x := by
    unfold w
    linarith only [mul_nonneg (sq_nonneg (R-lackIn F X x)) (non x (sub hx))]
  have pay := h.trans (sum_le_sum top)
  unfold w at pay
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at pay
  linarith only [pay,mul_le_mul_of_nonneg_left (cap K sub cl) (sq_nonneg R)]

theorem weighted_degree (non : ∀ x ∈ X, 0 ≤ v x)
    (cap : ∀ K ⊆ X, Complete F K → ∑ x ∈ K, v x ≤ 1)
    (mass : ∑ x ∈ X, v x = R) :
    (∑ x ∈ X, v x*((X.filter (F.Adj x)).card:ℝ)) ≤ R*(X.card-R) := by
  have eq (x) (_ : x ∈ X) :
      v x*((X.filter (F.Adj x)).card:ℝ)+(lackIn F X x:ℝ)*v x = X.card*v x := by
    have n : ((X.filter (F.Adj x)).card:ℝ)+lackIn F X x = X.card := by
      exact_mod_cast card_filter_add_card_filter_not (s:=X) (F.Adj x)
    rw [← n,add_mul]
    ring
  have all := sum_congr rfl eq
  rw [sum_add_distrib,← mul_sum,mass] at all
  have bill := weighted_holes non cap R
  rw [mass] at bill
  linarith only [bill,all]

end Erdos917
