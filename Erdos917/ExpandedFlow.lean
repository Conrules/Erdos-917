import Erdos917.DoubleRows
import Erdos917.ShareLocal

/-!
# Keep the missing pairs involving both single-anchor classes
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

variable {τ : ℕ}

structure ExpandedFlow (τ : ℕ)
    (n a c b d y v z X m D E H I J L M R O U V' T Z p r : ℝ) : Prop where
  shared : SharedFlow τ n a c b d y v z X m D E H I J L M R O (R+T) (L+V') p r
  single : 3*(T+V'+Z)+4*r^2 ≤ 3*(H+X*(c-(y+X))+(y*X-O)+2*X*r)
  both : 3*((R+T)+(L+U+V'+Z))+4*r^2 ≤
    3*(D+H+(y+X)*(c-(y+X))+I+2*(y*X-O)+2*X*r)

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V} {u H : ℝ} {m i q : ℕ}

set_option maxHeartbeats 1500000 in
theorem expanded_flow (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (scr : Screened G F) (s : ShoreData G F a (shore F a b c) m i q)
    (rate : TriangleRate F τ) (lim : τ ≤ 800)
    (minimum : ∀ x, u ≤ cost F 4 x)
    (floor : ∀ x ∈ shore F a b c, cost F 4 a ≤ cost F 4 x)
    (other : ∀ x ∈ singleView F b c a, cost F 4 a ≤ cost F 4 x)
    (budget : extraCost F (singleView F b c a) (cost F 4 a) ≤ H) :
    ∃ p r : ℝ, ExpandedFlow τ (Fintype.card V+2) u (cost F 4 a) (cost F 4 b) (cost F 4 c)
      (shore F a b c).card (shore F b c a).card (shore F c a b).card
      (singleView F b c a).card m (extraCost F (shore F a b c) (cost F 4 a))
      (extraCost F (shore F c a b) (cost F 4 c)) H
      (shoreArcs F (shore F a b c)) (shoreArcs F (shore F c a b))
      (between F a b c) (between F b c a) (between F c a b)
      (holes F (shore F a b c) (singleView F b c a))
      (holes F (shore F a b c) (singleView F a b c))
      (holes F (singleView F b c a) (shore F b c a))
      (holes F (shore F c a b) (singleView F b c a))
      (holes F (singleView F b c a) (singleView F a b c)) p r := by
  let A := shore F a b c
  let B := shore F b c a
  let D := shore F c a b
  let X := singleView F b c a
  have dis : Disjoint A X := by
    simp only [A,X,Finset.disjoint_left,mem_shore,mem_singleView]
    tauto
  let Y := singleView F a b c
  have by' : Disjoint B Y := by
    simp only [B,Y,Finset.disjoint_left,mem_shore,mem_singleView]
    tauto
  have dw : Disjoint D (A ∪ X) := by
    simp only [D,A,X,Finset.disjoint_left,mem_union,mem_shore,mem_singleView]
    tauto
  have db : Disjoint (D ∪ (A ∪ X)) (B ∪ Y) := by
    simp only [D,A,X,B,Y,Finset.disjoint_left,mem_union,mem_shore,mem_singleView]
    tauto
  have ab : between F a b c = holes F A B := by
    unfold between A B
    rw [shore_swap F b a c]
  have da : between F c a b = holes F D A := by
    unfold between A D
    rw [shore_swap F a c b]
  obtain ⟨p,r,pay⟩ := shared_local_flow t crit scr s rate minimum floor other budget
  have inside := rate.discount lim crit scr minimum (minimum a) other
    (b:=b) (fun _ hx => (mem_singleView.mp hx).1) le_rfl budget pay.right
  have one := single_budget F dw db dis budget inside
  have two := reduced_budget dw db dis budget inside
  rw [holes_disjoint F X by',Nat.cast_add] at one
  rw [holes_disjoint F D dis,Nat.cast_add,holes_rectangle F dis by'] at two
  have dp : (holes F D (A ∪ X):ℝ) = between F c a b+(holes F D X:ℝ) := by
    rw [da,holes_disjoint F D dis,Nat.cast_add]
  have qb : (holes F (A ∪ X) B:ℝ) = between F a b c+(holes F X B:ℝ) := by
    rw [ab,holes_reverse F _ B,holes_disjoint F B dis,
      holes_reverse F B A,holes_reverse F B X,Nat.cast_add]
  rw [show (holes F (shore F c a b) (shore F a b c ∪ singleView F b c a):ℝ) = _
    from dp,show (holes F (shore F a b c ∪ singleView F b c a) (shore F b c a):ℝ) = _
    from qb] at pay
  refine ⟨p,r,pay,?_,?_⟩
  · rw [add_assoc (holes F D X : ℝ)]
    exact one
  rw [ab,da]
  exact two

end Erdos917.Accounts
