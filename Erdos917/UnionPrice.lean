import Erdos917.UnionShore
import Erdos917.TriangleRate
import Erdos917.Cheapest

/-!
# Specializations to a uniform triangle bound and a cheapest triangle
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

open Accounts

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}
    {m i q τ : ℕ} {w P r u H : ℝ}

theorem ShoreData.union_rate (s : ShoreData G F a (shore F a b c) m i q)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (cap : CenterLimit G F (u-0.002*(Fintype.card V+2)))
    (rate : TriangleRate F τ) (minimum : ∀ z, u ≤ cost F 4 z)
    (floor : ∀ x ∈ shore F a b c, cost F 4 a ≤ cost F 4 x)
    (other : ∀ x ∈ singleView F b c a, cost F 4 a ≤ cost F 4 x)
    (budget : extraCost F (singleView F b c a) (cost F 4 a) ≤ H)
    (bound : r ≤ u+(τ : ℝ)/1000*(Fintype.card V+2)-2*cost F 4 a-cost F 4 b) :
    let h := ((shore F a b c).card : ℝ)-q-m-(overlap F a b+5 : ℝ)
    let D := 0.198*(Fintype.card V+2 : ℝ)+u+(shore F a b c).card+
      (singleView F b c a).card-2*m-2*cost F 4 a
    let R := extraCost F (shore F a b c) (cost F 4 a)-m*pairPrice F a b c+H
    ∀ d k j l : ℝ, d ≤ D → 0 ≤ k → 0 ≤ j → 0 ≤ l →
      0 ≤ j*(4*k*(1+k)*R+(h+k*(r-d))^2-4*k*h*r)+k*(l-j*r-h)^2 := by
  intro h D R d k j l hd hk hj hl
  have pay (x y : V) (tri : AnchorTriple F b x y) :
      r+cost F 4 a+cost F 4 a ≤ cost F 4 x+cost F 4 y := by
    linarith only [bound,rate tri minimum]
  refine s.union_price t crit pair le cap floor (Or.inl rfl) other le_rfl budget
    pay d k j l ?_ hk hj hl
  unfold D at hd
  linarith only [hd]

theorem ShoreData.union_cheapest (s : ShoreData G F a (shore F a b c) m i q)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (cap : CenterLimit G F P) (ch : Cheapest F a b c)
    (minimum : ∀ x, P ≤ cost F 4 x)
    (allow : w = pairPrice F a b c ∨ w = pairPrice F a c b)
    (budget : extraCost F (singleView F b c a) P ≤ H) :
    let r := cost F 4 c-P
    let h := ((shore F a b c).card : ℝ)-q-m-(overlap F a b+5 : ℝ)
    let D := 0.2*(Fintype.card V+2 : ℝ)+(shore F a b c).card+
      (singleView F b c a).card-2*m-cost F 4 a
    let R := extraCost F (shore F a b c) (cost F 4 a)-m*w+H
    ∀ d k j l : ℝ, d ≤ D → 0 ≤ k → 0 ≤ j → 0 ≤ l →
      0 ≤ j*(4*k*(1+k)*R+(h+k*(r-d))^2-4*k*h*r)+k*(l-j*r-h)^2 := by
  intro r h D R d k j l hd hk hj hl
  have pay (x y : V) (tri : AnchorTriple F b x y) :
      r+cost F 4 a+P ≤ cost F 4 x+cost F 4 y := by
    unfold r
    linarith only [ch b x y tri]
  refine s.union_price t crit pair le cap (ch.shore t) allow (fun x _ => minimum x) (minimum a)
    budget pay d k j l ?_ hk hj hl
  unfold D at hd
  linarith only [hd]

end Erdos917
