import Erdos917.DemandTriple
import Erdos917.WeightedArcs
import Erdos917.TriangleRate
import Erdos917.CappedFlow

/-!
# Pricing a batch of vertices with prescribed missing pairs

The degree estimate is applied within one retained neighborhood.
An edge there makes a triangle with its center, and a triangle there
makes a four-clique. At a triangle rate up to 800 thousandths, these
two estimates give exactly the clique weights used in the argument.
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {τ : ℕ} {b : V}
    {W H D : Finset V} {a c r h d t : ℝ}

theorem TriangleRate.prices (rate : TriangleRate F τ) (lim : τ ≤ 800)
    (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (minimum : ∀ x, a ≤ cost F 4 x) (ac : a ≤ c)
    (floor : ∀ x ∈ W, c ≤ cost F 4 x) (adj : ∀ x ∈ W, F.Adj b x)
    (price : r ≤ a+(τ : ℝ)/1000*(Fintype.card V+2)-2*c-cost F 4 b) :
    Concentration.Prices F (fun x => cost F 4 x-c) W r r := by
  refine ⟨fun x hx => sub_nonneg.mpr (floor x hx),?_,?_,?_⟩
  · intro x hx y hy xy
    have tr : AnchorTriple F b x y := ⟨adj x hx,adj y hy,xy⟩
    linarith only [rate tr minimum,price]
  · intro x hx y hy z hz xy xz yz
    have tr : AnchorTriple F b x y := ⟨adj x hx,adj y hy,xy⟩
    have lb := tr.shifted_cost_16 crit pair.narrow le (adj z hz) xz yz
    have bound : (τ : ℝ) ≤ 800 := by exact_mod_cast lim
    have shift : 0 ≤ (Fintype.card V : ℝ)+2 := by positivity
    linarith only [minimum b,ac,price,lb,mul_le_mul_of_nonneg_right bound shift]
  intro x hx y hy z hz p hp xy xz xp yz yp
  have tr : AnchorTriple F b x y := ⟨adj x hx,adj y hy,xy⟩
  exact tr.retained_independent crit pair le (adj z hz) xz yz (adj p hp) xp yp

theorem TriangleRate.demand (rate : TriangleRate F τ) (lim : τ ≤ 800)
    (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (minimum : ∀ x, a ≤ cost F 4 x) (ac : a ≤ c)
    (floor : ∀ x ∈ W, c ≤ cost F 4 x) (adj : ∀ x ∈ W, F.Adj b x)
    (dis : Disjoint W D) (size : (W.card : ℝ) ≤ c)
    (sub : H ⊆ W) (keep : h ≤ H.card)
    (rows : ∀ p ∈ H, t ≤ (lackIn F D p : ℝ))
    (slack : h+d ≤ t+(W.card : ℝ)-c)
    (price : r ≤ a+(τ : ℝ)/1000*(Fintype.card V+2)-2*c-cost F 4 b)
    (hr : 0 ≤ r) :
    4*r*h ≤ 4*extraCost F W c+3*(r-d)^2 := by
  have val := rate.prices lim crit pair le minimum ac floor adj price
  refine Demand.triple_demand val hr sub ?_ keep slack
  intro p hp
  have row := demand_cap F dis size (floor _ (sub hp))
  have topped : truncated F W D p ≤ ((W.filter (F.Adj p)).card : ℝ) :=
    min_le_left _ _
  linarith only [row,rows p hp,topped]

end Erdos917
