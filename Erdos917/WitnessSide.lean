import Erdos917.PairStar
import Erdos917.RatePlaceSet

/-!
# The charges for witnesses of two different shores

The first comparison charges both endpoints of the selected private
edges. The second uses only the witnesses from the third shore. They
will be applied separately with the same exterior upper bound.
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

def WitnessCharge (r h d U : ℝ) : Prop :=
  ∀ k l w : ℝ, 0 ≤ k → 0 ≤ l → w ≤ d →
    0 ≤ k*(4*U+3*(r-w)^2-4*r*h)+(l-k*r-h)^2

structure WitnessSide (τ : ℕ) (s b c : Side) (n S z u H : ℝ) : Prop where
  pair : WitnessCharge (u+(τ : ℝ)/1000*n-2*s.c-b.c) (s.y-s.q-s.m-c.o)
    (2*s.y+(b.o-z)+c.y-2*s.c-3*s.m) (s.D-s.m*(2*n-S-s.c-b.c)+H+3*c.D)
  third : WitnessCharge (u+(τ : ℝ)/1000*n-2*s.c-b.c) (c.y-c.q-c.m-s.o)
    (c.m+s.o-c.o) (s.D+H)

structure WitnessSet (τ : ℕ) (t : Data) (L R : ℝ) : Prop where
  first : WitnessSide τ t.a t.b t.d t.n t.sum t.z t.a.c L
  second : WitnessSide τ t.b t.a t.d t.n t.sum t.z t.a.c R

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}
    {m i q m₂ b₂ q₂ m₃ b₃ q₃ τ : ℕ} {u H S : ℝ}

theorem witness_side (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (scr : Screened G F) (rate : TriangleRate F τ) (lim : τ ≤ 800)
    (s : ShoreData G F a (shore F a b c) m i q)
    (v : ShoreData G F c (shore F c a b) m₃ b₃ q₃)
    (minimum : ∀ x, u ≤ cost F 4 x)
    (floor : ∀ x ∈ shore F a b c, cost F 4 a ≤ cost F 4 x)
    (other : ∀ x ∈ singleView F b c a, cost F 4 a ≤ cost F 4 x)
    (third : ∀ x ∈ shore F c a b, cost F 4 c ≤ cost F 4 x)
    (budget : extraCost F (singleView F b c a) (cost F 4 a) ≤ H)
    (sum : cost F 4 a+cost F 4 b+cost F 4 c = S)
    (cap : (τ : ℝ)/1000*(Fintype.card V+2) ≤ 2*((Fintype.card V : ℝ)+2)-S) :
    WitnessSide τ (side F a b c m i q) (side F b c a m₂ b₂ q₂) (side F c a b m₃ b₃ q₃)
      (Fintype.card V+2) S ((missesThree F a b c).card+5 : ℝ) u H := by
  constructor
  · have p := s.paired_tangent t crit scr.toCoupled scr.le rate lim minimum floor other
      third budget (le_refl _) (le_of_lt (by norm_num : (0 : ℝ) < 3)) le_rfl (by
        unfold pairPrice
        linarith only [cap,sum,minimum a])
    dsimp only at p
    rw [singleView_count,miss_rotate F a b c] at p
    unfold pairPrice at p
    rw [sum] at p
    exact p
  exact v.demand_bound t crit scr.toCoupled scr.le rate lim minimum floor other budget

end Erdos917.Accounts
