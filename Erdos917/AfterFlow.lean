import Erdos917.ClassFlow

/-!
# Payment after deleting the endpoints of the shore matching

All missing pairs with the third shore are counted before deletion.
The cost spent by the matching is removed before pricing the rest.
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

def AfterFlow (n a S c b d y v z X m D E H J M P : ℝ) : Prop :=
  ∀ k h : ℝ, 0 ≤ k → 0 ≤ h →
    0 ≤ 4*h*(2*k*(D+H-m*(2*n-S-c-b))+H+X*(c-(y+X)+2*m)-
      (z*(d+(y+X)+v-n)+E+J-M-P)) + ((1+h)*((X+z)/2)-k*h*(a+0.758*n-2*c-b))^2

theorem AfterFlow.mono {n a S c b d y v z X m D E H J M P H' : ℝ}
    (h : AfterFlow n a S c b d y v z X m D E H J M P) (lim : H ≤ H') :
    AfterFlow n a S c b d y v z X m D E H' J M P := by
  intro k r hk hr
  apply (h k r hk hr).trans
  linarith only [mul_le_mul_of_nonneg_left lim
    (show 0 ≤ 4*r*(2*k+1) by positivity)]

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V} {m i q : ℕ} {u S H : ℝ}

theorem after_flow (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (scr : Screened G F)
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2)
    (s : ShoreData G F a (shore F a b c) m i q)
    (minimum : ∀ x, u ≤ cost F 4 x)
    (floor : ∀ x ∈ shore F a b c, cost F 4 a ≤ cost F 4 x)
    (other : ∀ x ∈ singleView F b c a, cost F 4 a ≤ cost F 4 x)
    (budget : extraCost F (singleView F b c a) (cost F 4 a) ≤ H)
    (tot : S = cost F 4 a+cost F 4 b+cost F 4 c) :
    AfterFlow (Fintype.card V+2) u S (cost F 4 a) (cost F 4 b) (cost F 4 c)
      (shore F a b c).card (shore F b c a).card (shore F c a b).card
      (singleView F b c a).card m (extraCost F (shore F a b c) (cost F 4 a))
      (extraCost F (shore F c a b) (cost F 4 c)) H (shoreArcs F (shore F c a b))
      (between F c a b) (between F b c a) := by
  let A := shore F a b c
  let B := shore F b c a
  let D := shore F c a b
  let X := singleView F b c a
  obtain ⟨R,incl,size,paid⟩ := s.rest t crit scr.toCoupled scr.le floor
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
  have lower (x) (hx : x ∈ A ∪ X) : cost F 4 a ≤ cost F 4 x :=
    (mem_union.mp hx).elim (floor x) (other x)
  have sub : A ∪ X ⊆ absent F a := by
    simp only [A,X,Finset.subset_iff,mem_union,mem_absent,mem_shore,mem_singleView]
    tauto
  have fit : ((A ∪ X).card : ℝ) ≤ cost F 4 a :=
    (Nat.cast_le.mpr (card_le_card sub)).trans (le_add_of_nonneg_right (by norm_num))
  have charge (x) (hx : x ∈ A ∪ X) (y) (hy : y ∈ A ∪ X) (xy : F.Adj x y) :
      u+0.758*(Fintype.card V+2)-2*cost F 4 a-cost F 4 b ≤
        cost F 4 x-cost F 4 a+(cost F 4 y-cost F 4 a) := by
    have triple : AnchorTriple F b x y := ⟨common _ hx,common _ hy,xy⟩
    linarith only [triple.cost_gap_758 crit scr low minimum]
  have lim : extraCost F (R ∪ X) (cost F 4 a) ≤
      extraCost F A (cost F 4 a)+H-m*pairPrice F a b c := by
    unfold extraCost at *
    rw [sum_union (dis.mono_left incl)]
    unfold A X
    linarith only [paid,budget]
  have subR : R ∪ X ⊆ A ∪ X := union_subset_union incl (Finset.Subset.refl X)
  have fitR := le_trans (Nat.cast_le.mpr (card_le_card subR)) fit
  intro k h hk hh
  have bound := truncated_tangent F subset_union_right (dw.symm.mono_left subR) fitR
    (fun _ hx => lower _ (subR hx))
    (fun _ hx _ hy => charge _ (subR hx) _ (subR hy)) lim budget hk hh
  rw [card_union_of_disjoint (dis.mono_left incl),Nat.cast_add,size] at bound
  unfold pairPrice at bound
  have need := le_trans (add_le_add le_rfl (shoreArcs_le F D)) req
  rw [da,db',tot]
  dsimp only [A,B,D,X] at need bound ⊢
  linarith only [bound,mul_le_mul_of_nonneg_left need hh]

end Erdos917.Accounts