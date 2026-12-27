import Erdos917.ShiftBudget

/-!
# Rank inequalities at every replacement for one anchor

The variables P and Q stand for the missing pairs from the
enlarged shore into the third and second shore respectively.
The variable R is a sum of cover sizes.
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

def Reanchored (n a S c b d y v z X m j D E H I J M : ℝ) : Prop :=
  let g := y+X
  let U := D+H
  let A := 2*g-c
  let B := 2*v-b-j
  let T := 2*n-2*c-2*b-d
  ∃ P Q R : ℝ, z*(d+g+v-n)+E+J-M ≤ P ∧
    (∀ k h : ℝ, 0 ≤ k → 0 ≤ h →
      0 ≤ 4*h*((2*k+1)*U-2*k*m*(2*n-S-c-b)+g*(c-g)+I+4*m*X-(P+Q))+
        ((1+h)*(g-2*m)-k*h*(a+0.758*n-2*c-b))^2) ∧
    (∀ k h : ℝ, 0 ≤ k → 0 ≤ h →
      0 ≤ 4*h*(k*(U+E)-R)+((1+h)*((2*z+g)/4)-(k/2)*h*T)^2) ∧
    ∀ L t : ℝ, 0 ≤ L → 0 ≤ t →
      2*t*L*(z*(A+L*B)-2*(2*P+R+2*L*M)) ≤ t^2*((A-L*B)^2+4*L*Q)+(L*z)^2

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}
    {m i q j l r : ℕ} {u S H : ℝ}

set_option maxHeartbeats 1500000 in
theorem reanchor_shore (t : AnchorTriple F a b c)
    (crit : EdgeCritical G 5) (scr : Screened G F)
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2)
    (s : ShoreData G F a (shore F a b c) m i q)
    (s' : ShoreData G F b (shore F b c a) j l r)
    (lower : ∀ x ∈ shore F c a b, cost F 4 c ≤ cost F 4 x)
    (minimum : ∀ x, u ≤ cost F 4 x)
    (floor : ∀ x ∈ shore F a b c, cost F 4 a ≤ cost F 4 x)
    (other : ∀ x ∈ singleView F b c a, cost F 4 a ≤ cost F 4 x)
    (budget : extraCost F (singleView F b c a) (cost F 4 a) ≤ H)
    (tot : S = cost F 4 a+cost F 4 b+cost F 4 c) :
    Reanchored (Fintype.card V+2) u S (cost F 4 a) (cost F 4 b) (cost F 4 c)
      (shore F a b c).card (shore F b c a).card (shore F c a b).card
      (singleView F b c a).card m j (extraCost F (shore F a b c) (cost F 4 a))
      (extraCost F (shore F c a b) (cost F 4 c)) H
      (shoreArcs F (shore F a b c)) (shoreArcs F (shore F c a b))
      (between F b c a) := by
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
  have seen (x) (hx : x ∈ D) : F.Adj a x ∧ F.Adj b x := ((mem_shore F).mp hx).2.2
  have left (x) (hx : x ∈ A ∪ X) : x ≠ a ∧ ¬F.Adj a x ∧ F.Adj b x := by
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨ne,miss,adj,_⟩ := (mem_shore F).mp hx
      exact ⟨ne,miss,adj⟩
    obtain ⟨adj,nc,na⟩ := mem_singleView.mp hx
    exact ⟨by rintro rfl; exact nc t.ac.symm,na,adj⟩
  have right (x) (hx : x ∈ B) : x ≠ b ∧ ¬F.Adj b x ∧ F.Adj a x := by
    obtain ⟨ne,miss,_,adj⟩ := (mem_shore F).mp hx
    exact ⟨ne,miss,adj⟩
  have minCost (x) (hx : x ∈ A ∪ X) : cost F 4 a ≤ cost F 4 x :=
    (mem_union.mp hx).elim (floor x) (other x)
  have req := flow_demand F t.ab.ne keep dw db seen (cost F 4 c)
  have bill := shift_budget t crit scr low rfl s minimum
    (fun x hx => (left x hx).2.2) minCost budget tot dw db dis
  obtain ⟨R,paid,rank⟩ := shift_collection crit scr.toCoupled scr.le t.ab seen
    left right minCost lower s'
  have bc : between F b c a = holes F D B := by
    unfold between D B
    rw [shore_swap F c b a,holes_reverse]
  rw [bc]
  rw [card_union_of_disjoint dis,Nat.cast_add] at req rank paid
  have lim : extraCost F (A ∪ X) (cost F 4 a) ≤ extraCost F A (cost F 4 a)+H := by
    unfold extraCost
    rw [sum_union dis]
    exact add_le_add le_rfl budget
  refine ⟨holes F D (A ∪ X),holes F (A ∪ X) B,R,?_,bill,?_,rank⟩
  · apply sub_le_iff_le_add.mpr
    exact (add_le_add le_rfl (shoreArcs_le F _)).trans req
  intro k h hk hh
  apply (paid k h hk hh).trans
  apply add_le_add _ le_rfl
  exact mul_le_mul_of_nonneg_left (sub_le_sub (mul_le_mul_of_nonneg_left (add_le_add lim le_rfl) hk) le_rfl) (by positivity)

end Erdos917.Accounts