import Erdos917.GroupRest
import Erdos917.SplitBudget

/-!
# A shore and the vertices seeing only the opposite anchor

The third shore sends missing pairs into two classes. For one of
them the cost available for internal arcs excludes the matched
vertices of the corresponding shore.
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

def Placement (n a S c b d y v z X m D E H I J M P : ℝ) : Prop :=
  let g := y+X
  let required := z*(d+g+v-n)+E+J-P+M-g*(c-g)-I-4*m*X
  ∀ k h : ℝ, 0 ≤ k → 0 ≤ h →
    0 ≤ 4*h*((2*k+1)*(D+H)-2*k*m*(2*n-S-c-b)-required) +
      ((1+h)*(g-2*m)-k*h*(a+0.758*n-2*c-b))^2

theorem Placement.mono {n a S c b d y v z X m D E H I J M P H' : ℝ}
    (h : Placement n a S c b d y v z X m D E H I J M P) (lim : H ≤ H') :
    Placement n a S c b d y v z X m D E H' I J M P := by
  intro k r hk hr
  apply (h k r hk hr).trans
  linarith only [mul_le_mul_of_nonneg_left lim
    (show 0 ≤ 4*r*(2*k+1) by positivity)]

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}
    {m i q : ℕ} {u S H : ℝ}

theorem place_shore (t : AnchorTriple F a b c)
    (crit : EdgeCritical G 5) (scr : Screened G F)
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2)
    (s : ShoreData G F a (shore F a b c) m i q)
    (minimum : ∀ x, u ≤ cost F 4 x)
    (floor : ∀ x ∈ shore F a b c, cost F 4 a ≤ cost F 4 x)
    (other : ∀ x ∈ singleView F b c a, cost F 4 a ≤ cost F 4 x)
    (budget : extraCost F (singleView F b c a) (cost F 4 a) ≤ H)
    (tot : S = cost F 4 a+cost F 4 b+cost F 4 c) :
    Placement (Fintype.card V+2) u S (cost F 4 a) (cost F 4 b) (cost F 4 c)
      (shore F a b c).card (shore F b c a).card (shore F c a b).card
      (singleView F b c a).card m (extraCost F (shore F a b c) (cost F 4 a))
      (extraCost F (shore F c a b) (cost F 4 c)) H
      (shoreArcs F (shore F a b c)) (shoreArcs F (shore F c a b))
      (between F a b c) (between F b c a) := by
  let A := shore F a b c
  let B := shore F b c a
  let D := shore F c a b
  let X := singleView F b c a
  obtain ⟨R,sub,size,paid⟩ := s.rest t crit scr.toCoupled scr.le floor
  have dis : Disjoint A X := by
    simp only [A,X,Finset.disjoint_left,mem_shore,mem_singleView]
    tauto
  have keep : Disjoint (D ∪ (A ∪ X) ∪ B) {a,b} := by
    rw [Finset.disjoint_left]
    intro p hp hab
    simp only [mem_insert,mem_singleton] at hab
    rcases hab with rfl | rfl <;>
      simp only [D,A,X,B,mem_union,mem_shore,mem_singleView] at hp <;>
      simp_all only [t.ab,t.ab.symm,t.ac.symm,t.bc.symm,SimpleGraph.irrefl,
        not_true_eq_false,not_false_eq_true,ne_eq,or_false,and_false,false_and]
  have dw : Disjoint D (A ∪ X) := by
    simp only [D,A,X,Finset.disjoint_left,mem_union,mem_shore,mem_singleView]
    tauto
  have db : Disjoint (D ∪ (A ∪ X)) B := by
    simp only [D,A,X,B,Finset.disjoint_left,mem_union,mem_shore,mem_singleView]
    tauto
  have req := group_after_removal F t.ab.ne keep dw db
    (fun x hx => ((mem_shore F).mp hx).2.2) dis sub size (cost F 4 c) (cost F 4 a)
  have common (x) (hx : x ∈ R ∪ X) : F.Adj b x := by
    rcases mem_union.mp hx with hx | hx
    · exact ((mem_shore F).mp (sub hx)).2.2.1
    exact (mem_singleView.mp hx).1
  have minCost (x) (hx : x ∈ R ∪ X) : cost F 4 a ≤ cost F 4 x :=
    (mem_union.mp hx).elim (fun h => floor x (sub h)) (other x)
  have lim : extraCost F (R ∪ X) (cost F 4 a) ≤
      extraCost F A (cost F 4 a)+H-m*pairPrice F a b c := by
    unfold extraCost at *
    rw [sum_union (dis.mono_left sub)]
    unfold A
    unfold X
    linarith only [paid,budget]
  intro k h hk hh
  have bound := internal_group crit scr low minimum minCost common lim hk hh
  rw [card_union_of_disjoint (dis.mono_left sub),Nat.cast_add,size] at bound
  have ab : between F a b c = holes F A B := by
    unfold between A B
    rw [shore_swap F b a c]
  have bc : between F b c a = holes F D B := by
    unfold between D B
    rw [shore_swap F c b a,holes_reverse]
  rw [ab,bc,tot]
  dsimp only [A,B,D,X] at req bound ⊢
  unfold pairPrice at bound
  linarith only [bound,mul_le_mul_of_nonneg_left (le_trans req
    (add_le_add (add_le_add le_rfl budget) le_rfl)) hh]

end Erdos917.Accounts