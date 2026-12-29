import Erdos917.SavedFlow

/-!
# Joint accounting of the matching and the third-shore demand
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

variable {τ : ℕ}

def SavedLocalFlow (τ : ℕ) (n a c b d y v z X m D E H J M P : ℝ) : Prop :=
  ∀ k h : ℝ, 0 ≤ k → 0 ≤ h →
    0 ≤ 4*k*h*(k*(D-m*(2*n-(c+b+d)-c-b)+H)+h*H+H+X*(c-(y+X)+m)-
      (z*(d+(y+X)+v-n)+E+J-M-P)) + (k*z+h*X-k*h*(a+(τ : ℝ)/1000 * n-2*c-b))^2

theorem SavedLocalFlow.mono {n a c b d y v z X m D E H J M P H' : ℝ}
    (h : SavedLocalFlow τ n a c b d y v z X m D E H J M P) (lim : H ≤ H') :
    SavedLocalFlow τ n a c b d y v z X m D E H' J M P := by
  intro k r hk hr
  apply (h k r hk hr).trans
  linarith only [mul_le_mul_of_nonneg_left lim
    (show 0 ≤ 4*k*r*(k+r+1) by positivity)]

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V} {u H : ℝ} {m i q : ℕ}

theorem saved_local_flow (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (scr : Screened G F) (s : ShoreData G F a (shore F a b c) m i q)
    (rate : TriangleRate F τ)
    (minimum : ∀ x, u ≤ cost F 4 x)
    (floor : ∀ x ∈ shore F a b c, cost F 4 a ≤ cost F 4 x)
    (other : ∀ x ∈ singleView F b c a, cost F 4 a ≤ cost F 4 x)
    (budget : extraCost F (singleView F b c a) (cost F 4 a) ≤ H) :
    SavedLocalFlow τ (Fintype.card V+2) u (cost F 4 a) (cost F 4 b) (cost F 4 c)
      (shore F a b c).card (shore F b c a).card (shore F c a b).card
      (singleView F b c a).card m (extraCost F (shore F a b c) (cost F 4 a))
      (extraCost F (shore F c a b) (cost F 4 c)) H (shoreArcs F (shore F c a b))
      (between F c a b) (between F b c a) := by
  let A := shore F a b c
  let B := shore F b c a
  let D := shore F c a b
  let X := singleView F b c a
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
  have req := flow_demand F t.ab.ne keep dw db
    (fun x hx => ((mem_shore F).mp hx).2.2) (cost F 4 c)
  rw [holes_disjoint F D dis,holes_reverse F D X,card_union_of_disjoint dis,Nat.cast_add,Nat.cast_add] at req
  have da : between F c a b = holes F D A := by
    unfold between A D
    rw [shore_swap F a c b]
  have db' : between F b c a = holes F D B := by
    unfold between D B
    rw [shore_swap F c b a,holes_reverse]
  have common (x) (hx : x ∈ A ∪ X) : F.Adj b x := by
    rcases mem_union.mp hx with hx | hx
    · exact ((mem_shore F).mp hx).2.2.1
    exact (mem_singleView.mp hx).1
  have sub : A ∪ X ⊆ absent F a := by
    simp only [A,X,Finset.subset_iff,mem_union,mem_absent,mem_shore,mem_singleView]
    tauto
  have fit : ((A ∪ X).card : ℝ) ≤ cost F 4 a :=
    (Nat.cast_le.mpr (card_le_card sub)).trans (le_add_of_nonneg_right (by norm_num))
  have charge (x) (hx : x ∈ A ∪ X) (y) (hy : y ∈ A ∪ X) (xy : F.Adj x y) :
      u+(τ : ℝ)/1000 * (Fintype.card V+2)-2*cost F 4 a-cost F 4 b ≤
        cost F 4 x-cost F 4 a+(cost F 4 y-cost F 4 a) := by
    have triple : AnchorTriple F b x y := ⟨common _ hx,common _ hy,xy⟩
    linarith only [rate triple minimum]
  let U := extraCost F A (cost F 4 a)-m*pairPrice F a b c+H
  have row (x) (hx : x ∈ X) : RowPrice m ((A ∪ X).filter (F.Adj x)).card
      (u+(τ : ℝ)/1000 * (Fintype.card V+2)-2*cost F 4 a-cost F 4 b)
      (cost F 4 x-cost F 4 a) U := by
    have one := s.neighbor_price t crit scr rate minimum floor (common x (mem_union_right _ hx))
    have two := row_of_edges (z:=x) F X other (fun y hy xy =>
      charge y (mem_union_right _ hy) x (mem_union_right _ hx) xy.symm)
    rw [filter_union,card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _)),
      Nat.cast_add]
    intro r hr hrel
    exact ((one.add two) r hr hrel).trans (add_le_add le_rfl budget)
  have pos : 0 ≤ U := add_nonneg (sub_nonneg.mpr
    (s.marked t crit scr.toCoupled scr.le floor))
    (le_trans (sum_nonneg fun x hx => sub_nonneg.mpr (other x hx)) budget)
  intro k h hk hh
  have bound := saved_flow F dw.symm fit other row pos budget (Nat.cast_nonneg _) hk hh
  rw [card_union_of_disjoint dis,Nat.cast_add] at bound
  have need := le_trans (add_le_add le_rfl (shoreArcs_le F D)) req
  rw [da,db']
  dsimp only [U,pairPrice,A,B,D,X] at need bound ⊢
  linarith only [bound,mul_le_mul_of_nonneg_left need (show 0 ≤ 4*k*h by positivity)]

end Erdos917.Accounts
