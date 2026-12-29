import Erdos917.ShareLocal
import Erdos917.RankMeans

/-!
# A common choice of missing-pair counts for the row and rank estimates
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

def JointRows (τ : ℕ) (n a c b d y v z X m j D E H I J L M R : ℝ) : Prop :=
  let g := y+X
  ∃ O P Q p r h k e l : ℝ,
    SharedFlow τ n a c b d y v z X m D E H I J L M R O P Q p r ∧
    RankMeans z g v (2*n-2*c-2*b-d) (D+H) E P M Q
      (max 0 (2*g-c)) (max 0 (2*v-b-j)) h k e l

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}
    {m i q j l r : ℕ} {u H : ℝ} {τ : ℕ}

set_option maxHeartbeats 1500000 in
theorem shared_rank (t : AnchorTriple F a b c)
    (crit : EdgeCritical G 5) (scr : Screened G F)
    (rate : TriangleRate F τ)
    (s : ShoreData G F a (shore F a b c) m i q)
    (s' : ShoreData G F b (shore F b c a) j l r)
    (lower : ∀ x ∈ shore F c a b, cost F 4 c ≤ cost F 4 x)
    (minimum : ∀ x, u ≤ cost F 4 x)
    (floor : ∀ x ∈ shore F a b c, cost F 4 a ≤ cost F 4 x)
    (other : ∀ x ∈ singleView F b c a, cost F 4 a ≤ cost F 4 x)
    (budget : extraCost F (singleView F b c a) (cost F 4 a) ≤ H) :
    JointRows τ (Fintype.card V+2) u (cost F 4 a) (cost F 4 b) (cost F 4 c)
      (shore F a b c).card (shore F b c a).card (shore F c a b).card
      (singleView F b c a).card m j (extraCost F (shore F a b c) (cost F 4 a))
      (extraCost F (shore F c a b) (cost F 4 c)) H
      (shoreArcs F (shore F a b c)) (shoreArcs F (shore F c a b))
      (between F a b c) (between F b c a) (between F c a b) := by
  let A := shore F a b c
  let B := shore F b c a
  let D := shore F c a b
  let X := singleView F b c a
  have dis : Disjoint A X := by
    simp only [A,X,Finset.disjoint_left,mem_shore,mem_singleView]
    tauto
  let W := A ∪ X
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
  obtain ⟨p,r,flow⟩ := shared_local_flow t crit scr s rate minimum floor other budget
  obtain ⟨R,rn,ws,cs,rank⟩ := rank_sum crit scr.toCoupled scr.le t.ab seen left right minCost lower s'
  have un : 0 ≤ extraCost F W (cost F 4 a) :=
    sum_nonneg fun x hx => sub_nonneg.mpr (minCost x hx)
  have en : 0 ≤ extraCost F D (cost F 4 c) :=
    sum_nonneg fun x hx => sub_nonneg.mpr (lower x hx)
  have empty (e : (D.card:ℝ) = 0) : extraCost F D (cost F 4 c) = 0 := by
    have u := card_eq_zero.mp (show D.card = 0 by exact_mod_cast e)
    rw [u,extraCost,sum_empty]
  have cap : (holes F D B:ℝ) ≤ (D.card:ℝ)*B.card := by
    have up := sum_le_sum (s:=D) fun x _ =>
      (show lackIn F B x ≤ B.card from card_filter_le _ _)
    rw [sum_const,smul_eq_mul] at up
    unfold holes
    exact_mod_cast up
  have mx : max 0 (2*(W.card:ℝ)-cost F 4 a) ≤ 2*(W.card:ℝ) :=
    max_le (by positivity) (sub_le_self _ (by unfold cost; positivity))
  obtain ⟨h,k,e,l,avg⟩ := rank_means_exists
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) un en empty
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) cap mx (le_max_left _ _)
    rn ws cs rank
  have lim : extraCost F W (cost F 4 a) ≤ extraCost F A (cost F 4 a)+H := by
    unfold W extraCost
    rw [sum_union dis]
    exact add_le_add le_rfl budget
  have bc : between F b c a = holes F D B := by
    unfold between D B
    rw [shore_swap F c b a,holes_reverse]
  have ready := avg.mono lim
  unfold W at ready
  rw [card_union_of_disjoint dis,Nat.cast_add,← bc] at ready
  exact ⟨_,_,_,p,r,h,k,e,l,flow,ready⟩

end Erdos917.Accounts
