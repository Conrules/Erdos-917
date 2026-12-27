import Erdos917.CenterMatched
import Erdos917.CenterRates

/-!
# Simultaneous inequalities on the three single-anchor classes
-/

namespace Erdos917.Accounts
open Finset SimpleGraph
open scoped Classical

noncomputable def Side.afterMatch (s : Side) (n S j : ℝ) :=
  s.D-s.m*(2*n-S-s.c-j)

def ViewCharge (s i j : Side) (n S z u P d f g H : ℝ) : Prop :=
  let A := n-s.c-u-2*i.m-2*j.m-d
  0 ≤ H ∧ ∀ k : ℝ, 0 ≤ k → k ≤ 2 →
    0 ≤ 4*k*(H+k*(i.afterMatch n S f+j.afterMatch n S g)-(s.o-z)*(d-P))+
      ((s.o-z)-k*A)^2

structure CenterData (t : Data) (P A B C : ℝ) : Prop where
  first : ViewCharge t.a t.b t.d t.n t.sum t.z t.u P t.b.c t.a.c t.a.c A
  second : ViewCharge t.b t.d t.a t.n t.sum t.z t.u P t.a.c t.a.c t.b.c B
  third : ViewCharge t.d t.a t.b t.n t.sum t.z t.u P t.a.c t.b.c t.a.c C
  cost : FloorRates t P (A+B+C)

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}
    {d f g P S : ℝ} {m i q l j r : ℕ}

theorem view_charge (t : AnchorTriple F a b c) (best : Cheapest F a b c)
    (crit : EdgeCritical G 5) (scr : Screened G F) (hp : ∀ z, P ≤ cost F 4 z)
    (s : ShoreData G F b (shore F b c a) m i q)
    (z : ShoreData G F c (shore F c a b) l j r)
    (db : d ≤ cost F 4 b) (dc : d ≤ cost F 4 c)
    (fb : f = cost F 4 c ∨ f = cost F 4 a)
    (gc : g = cost F 4 a ∨ g = cost F 4 b)
    (sum : S = cost F 4 a+cost F 4 b+cost F 4 c) (m₀ i₀ q₀ : ℕ) :
    ViewCharge (side F a b c m₀ i₀ q₀) (side F b c a m i q) (side F c a b l j r)
      (Fintype.card V+2) S ((missesThree F a b c).card+5) (common3 F a b c).card
      P d f g (extraCost F (singleView F a b c) P) := by
  let w := 2*(Fintype.card V+2 : ℝ)-S-cost F 4 b-f
  let v := 2*(Fintype.card V+2 : ℝ)-S-cost F 4 c-g
  have wb : w = pairPrice F b c a ∨ w = pairPrice F b a c := by
    unfold pairPrice w
    rcases fb with rfl | rfl
    · left; rw [sum]; ring
    right; rw [sum]; ring
  have vc : v = pairPrice F c a b ∨ v = pairPrice F c b a := by
    unfold pairPrice v
    rcases gc with rfl | rfl
    · left; rw [sum]; ring
    right; rw [sum]; ring
  refine ⟨sum_nonneg (fun x _ => sub_nonneg.mpr (hp x)),?_⟩
  intro k hk top
  have raw := best.view_price t crit scr.toCoupled scr.le s z db dc wb vc P hk top _ le_rfl
  rw [singleView_count] at raw
  exact raw

end Erdos917.Accounts