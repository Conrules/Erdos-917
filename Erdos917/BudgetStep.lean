import Erdos917.BudgetReduce

/-!
# A reduction for a vertex with large missing degree
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}
    {C : Finset V}

/-- A smaller first shore with a strictly smaller reserve.
The number of lost nonedges covers the change in the target product. -/
theorem step (an : Anchors F a b c A B)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (l : CoverSupply G a A U S P d r i) (m : CoverSupply G b B W T Q d r j)
    (hd : 0 < d) (rate : r ≤ d) (half : d ≤ 2*r) (more : (A \ U).card < i)
    (heavy : ¬Light G B A d r j) :
    ∃ A' U' S' P' i', A' ⊆ A ∧ i' < i ∧ CoverSupply G a A' U' S' P' d r i' ∧
      d * holes G A' B + r * ((i - i') * j) ≤ d * holes G A B := by
  unfold Light at heavy
  push Not at heavy
  obtain ⟨x,hx,cost⟩ := heavy
  obtain ⟨_,color⟩ := an.binary crit le nar
  obtain ⟨f,h⟩ := l.stable.matching color
  rcases repair_or_tight h x with ⟨g,mate⟩ | ⟨C,t⟩
  · cases i with
    | zero => omega
    | succ i =>
      refine ⟨A.erase x,U.erase x,S.erase x,P,i,erase_subset _ _,Nat.lt_succ_self i,
        l.erase more half mate,?_⟩
      rw [Nat.add_sub_cancel_left,Nat.one_mul,← erase_row G B hx,Nat.mul_add d]
      exact Nat.add_le_add_left cost _
  · have cap := card_le_card t.sub
    have ne := card_pos.mpr t.nonempty
    refine ⟨A \ block C f,U \ C.image f,S \ C.image f,P \ C,i-C.card,
      sdiff_subset,by omega,t.trim h l rate,?_⟩
    have sum := paired_cost h t.sub (pair_costs an crit le nar m h hd half)
    have part : block C f ⊆ A := paired_subset h t.sub
    rw [show i-(i-C.card) = C.card by omega,← split_cost G B part,Nat.mul_add d]
    exact Nat.add_le_add_left (Nat.mul_le_mul rate sum) _

theorem first_payment {z : ℕ} (sub : z ≤ i) {a b : ℕ} (small : r*(z*j) ≤ d*a)
    (pay : d*a+r*((i-z)*j) ≤ d*b) : r*(i*j) ≤ d*b := by
  have eq : r*(i*j) = r*(z*j)+r*((i-z)*j) := by
    rw [← Nat.mul_add,← Nat.add_mul,Nat.add_sub_of_le sub]
  rw [eq]
  exact (Nat.add_le_add_right small _).trans pay

end Erdos917.Budget
