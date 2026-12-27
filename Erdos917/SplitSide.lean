import Erdos917.PartPrice
import Erdos917.RestShore

/-!
# Two versions of a single-anchor rectangle

One uses the entire shore. The other discards the matched
endpoints and subtracts their mandatory charge. Both use the
same exterior total, and the two slope parameters are independent.
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

def RectangleBound (M X Y D H t : ℝ) : Prop :=
  ∀ k l : ℝ, 0 ≤ k → 0 ≤ l →
    0 ≤ 4*k*l*(M+k*D+l*H-X*Y) + (k*X+l*Y-k*l*t)^2

structure SplitSide (s : Side) (r : Loss) (n S a u p q H Y center : ℝ) : Prop where
  whole : RectangleBound (s.available r u p q) s.y Y s.D H
    (a+0.758*n-2*s.c-center)
  rest : RectangleBound (s.available r u p q) (s.y-2*s.m) Y
    (s.D-s.m*(2*n-S-s.c-center)) H (a+0.758*n-2*s.c-center)

structure SplitPrice (t : Data) (x y : Loss) (w L R : ℝ) : Prop where
  left : SplitSide t.a x t.n t.sum t.a.c t.u t.ab t.da L (t.b.o-t.z) t.b.c
  right : SplitSide t.b y t.n t.sum t.a.c t.u t.bd t.ab R (t.a.o-t.z) t.a.c
  nonLeft : 0 ≤ L
  nonRight : 0 ≤ R
  combined : L+R ≤ t.left-w

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c j x y z : V}
    {B : Finset V} {m i q : ℕ} {S : ℝ}

theorem split_side (h : GreedyTriangle F x y z) (t : AnchorTriple F a b c)
    (crit : EdgeCritical G 5) (scr : Screened G F)
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2)
    (s : ShoreData G F a (shore F a b c) m i q) (ch : Chargeable F x y z a (shore F a b c))
    (sub : B ⊆ exterior F a b c) (see : ∀ p ∈ B, F.Adj j p) (adj : j = b ∨ j = c)
    (tot : S = cost F 4 a + cost F 4 b + cost F 4 c) :
    SplitSide (side F a b c m i q) (losses G F a b c m q) (Fintype.card V+2)
      S (cost F 4 x) (common3 F a b c).card (between F a b c) (between F c a b)
      (∑ p ∈ B, residualCost F x y z p) B.card (cost F 4 j) := by
  have use (A : Finset V) (inc : A ⊆ shore F a b c) (D : ℝ)
      (bound : extraCost F A (cost F 4 a) ≤ D) :
      RectangleBound ((side F a b c m i q).available (losses G F a b c m q)
        (common3 F a b c).card (between F a b c) (between F c a b))
        A.card B.card D (∑ p ∈ B, residualCost F x y z p)
        (cost F 4 x + 0.758*(Fintype.card V+2) - 2*cost F 4 a - cost F 4 j) := by
    intro k l hk hl
    have price := part_price h crit scr low ch sub see adj inc bound hk hl
    dsimp only at price
    have less := s.available scr.le inc sub
    exact price.trans (add_le_add (mul_le_mul_of_nonneg_left
      (sub_le_sub (add_le_add (add_le_add less le_rfl) le_rfl) le_rfl) (by positivity)) le_rfl)
  refine ⟨use _ (Subset.refl _) _ le_rfl,?_⟩
  let w := 2*(Fintype.card V+2 : ℝ)-S-cost F 4 a-cost F 4 j
  have costEq : w = pairPrice F a b c ∨ w = pairPrice F a c b := by
    rcases adj with rfl | rfl
    · left
      simp only [w,tot,pairPrice]
    right
    simp only [w,tot,pairPrice]
    ring
  obtain ⟨A,inc,sz,pay⟩ := s.rest_price t crit scr.toCoupled scr.le ch.inside costEq
  have est := use A inc _ pay
  rw [sz] at est
  exact est

end Erdos917.Accounts
