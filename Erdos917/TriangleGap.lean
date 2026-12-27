import Erdos917.UniformViews
import Erdos917.FloorCertificate
import Erdos917.UniformTriangle

/-!
# The cost of every retained triangle

Whenever the screened graph has low total cost, the sum of the
three shifted costs exceeds the global lower bound by more than
0.711 times the shifted order. The choice of triangle is arbitrary.
-/

namespace Erdos917
open SimpleGraph Accounts
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V} {r : ℝ}

theorem AnchorTriple.ordered_floor (t : AnchorTriple F a b c)
    (crit : EdgeCritical G 5) (scr : Screened G F)
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2)
    (hp : ∀ z, r ≤ cost F 4 z) (ab : cost F 4 a ≤ cost F 4 b) (bc : cost F 4 b ≤ cost F 4 c) :
    r + 0.711*(Fintype.card V+2) < cost F 4 a+cost F 4 b+cost F 4 c := by
  by_contra! bad
  have price (z : V) : thresholdCost (Fintype.card V+2)
      (cost F 4 a+cost F 4 b+cost F 4 c) ≤ cost F 4 z :=
    (sub_le_iff_le_add.mpr bad).trans (hp z)
  obtain ⟨d,h,n,e⟩ := uniform_triangle t crit scr low ab bc price
  have bill : 3950*(d.n*d.n) ≤ 10000*d.C := Slots.Floor.verified h.bounded h.rows
  have pos : 0 < d.n := by rw [n]; positivity
  linarith only [sq_pos_of_pos pos,bill,e]

theorem AnchorTriple.cost_gap (t : AnchorTriple F a b c)
    (crit : EdgeCritical G 5) (scr : Screened G F)
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2) (hp : ∀ z, r ≤ cost F 4 z) :
    r + 0.711*(Fintype.card V+2) < cost F 4 a+cost F 4 b+cost F 4 c := by
  have first {x y z : V} (k : AnchorTriple F x y z)
      (xy : cost F 4 x ≤ cost F 4 y) (xz : cost F 4 x ≤ cost F 4 z) :
      r + 0.711*(Fintype.card V+2) < cost F 4 x+cost F 4 y+cost F 4 z := by
    rcases le_total (cost F 4 y) (cost F 4 z) with yz | zy
    · exact k.ordered_floor crit scr low hp xy yz
    have rev : AnchorTriple F x z y := ⟨k.ac,k.ab,k.bc.symm⟩
    linarith only [rev.ordered_floor crit scr low hp xz zy]
  rcases le_total (cost F 4 a) (cost F 4 b) with ab | ba
  · rcases le_total (cost F 4 a) (cost F 4 c) with ac | ca
    · exact first t ab ac
    linarith only [first t.rotate.rotate ca (ca.trans ab)]
  rcases le_total (cost F 4 b) (cost F 4 c) with bc | cb
  · linarith only [first t.rotate bc ba]
  linarith only [first t.rotate.rotate (cb.trans ba) cb]

end Erdos917