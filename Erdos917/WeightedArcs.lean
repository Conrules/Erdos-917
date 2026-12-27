import Erdos917.CliqueBound
import Erdos917.ExcessDegree
import Erdos917.SparseSubsets

/-!
# An unweighted edge estimate in the neighborhood of a vertex

An edge pays a price p, and a triangle pays the extra size of the
set. The factor in the bound accounts for both orders of each edge.
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {F G : SimpleGraph V} {A : Finset V}
    {u : V → ℝ} {k p : ℝ} {b : V}

theorem Concentration.Prices.arcs
    (h : Concentration.Prices F u A p A.card) :
    2*internalArcs F A ≤ 4*(∑ x ∈ A, u x)+((A.card : ℝ)-p)^2 := by
  have val := h.bound (w := fun _ => 1) (fun _ _ => zero_le_one) (by simp)
  have rowval (x : V) : Concentration.row F A (fun _ => 1) x =
      ((A.filter (F.Adj x)).card : ℝ) := by
    rw [Concentration.row,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp only [Concentration.score,one_mul,rowval,sum_sub_distrib,← mul_sum,
    internal_degree_sum] at val
  linarith only [val]

theorem neighborhood_charge (crit : EdgeCritical G 5) (pair : Coupled G F)
    (le : F ≤ G) (adj : ∀ x ∈ A, F.Adj b x)
    (non : ∀ x ∈ A, 0 ≤ u x) (hk : 0 ≤ k)
    (edge : ∀ x ∈ A, ∀ y ∈ A, F.Adj x y → p ≤ u x+u y)
    (triple : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, F.Adj x y → F.Adj x z → F.Adj y z →
      k*p+A.card ≤ k*(u x+u y+u z)) :
    2*internalArcs F A ≤ 4*k*(∑ x ∈ A, u x)+((A.card : ℝ)-k*p)^2 := by
  have law : Concentration.Prices F (fun x => k*u x) A (k*p) A.card := by
    refine ⟨fun x hx => mul_nonneg hk (non x hx),?_,?_,?_⟩
    · intro x hx y hy xy
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (edge x hx y hy xy) hk
    · intro x hx y hy z hz xy xz yz
      rw [← mul_add,← mul_add]
      exact triple x hx y hy z hz xy xz yz
    intro x hx y hy z hz t ht xy xz xt yz yt
    have core : AnchorTriple F b x y := ⟨adj _ hx,adj _ hy,xy⟩
    exact core.retained_independent crit pair le (adj _ hz) xz yz (adj _ ht) xt yt
  have bound := law.arcs
  rw [← mul_sum,← mul_assoc] at bound
  exact bound

variable [Fintype V] {x y z : V}

theorem AnchorTriple.shifted_cost_16 (t : AnchorTriple F b x y)
    (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G)
    (bz : F.Adj b z) (xz : F.Adj x z) (yz : F.Adj y z) :
    1.6*(Fintype.card V+2) ≤ cost F 4 b+cost F 4 x+cost F 4 y+cost F 4 z := by
  have pay := retained_four_cost crit nar le (fourAt_clique t bz xz yz)
  rw [Fin.sum_univ_four] at pay
  change 8 * Fintype.card V ≤ 5 * (lack F b + lack F x + lack F y + lack F z) + 44 at pay
  have h : 8 * (Fintype.card V : ℝ) ≤
      5 * ((lack F b : ℝ) + lack F x + lack F y + lack F z) + 44 := by exact_mod_cast pay
  unfold cost
  linarith only [h]

end Erdos917