import Erdos917.ShiftCost
import Erdos917.RankAggregate

/-!
# Varying the third anchor across the opposite shore
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {F G : SimpleGraph V} {W B D : Finset V}
    {a b : V} {m i q : ℕ} {d : ℝ}

set_option maxHeartbeats 1200000 in
theorem shift_collection (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (ab : F.Adj a b) (seen : ∀ z ∈ D, F.Adj a z ∧ F.Adj b z)
    (left : ∀ x ∈ W, x ≠ a ∧ ¬F.Adj a x ∧ F.Adj b x)
    (right : ∀ x ∈ B, x ≠ b ∧ ¬F.Adj b x ∧ F.Adj a x)
    (floor : ∀ x ∈ W, cost F 4 a ≤ cost F 4 x)
    (lower : ∀ z ∈ D, d ≤ cost F 4 z)
    (s : ShoreData G F b B m i q) :
    let A := 2*(W.card : ℝ)-cost F 4 a
    let C := 2*(B.card : ℝ)-cost F 4 b-m
    let T := 2*(Fintype.card V+2)-2*cost F 4 a-2*cost F 4 b-d
    ∃ R : ℝ, (∀ k h : ℝ, 0 ≤ k → 0 ≤ h →
      0 ≤ 4*h*(k*(extraCost F W (cost F 4 a)+extraCost F D d)-R)+
        ((1+h)*((2*(D.card : ℝ)+W.card)/4)-(k/2)*h*T)^2) ∧
      ∀ L t : ℝ, 0 ≤ L → 0 ≤ t →
      2*t*L*(D.card*(A+L*C)-2*(2*holes F D W+R+2*L*holes F D B)) ≤
        t^2*((A-L*C)^2+4*L*holes F W B)+(L*D.card)^2 := by
  intro A C T
  choose! r non cap price pairBound using fun z hz =>
    shift_row crit pair le ab (seen z hz).1 (seen z hz).2 left right floor s
  refine ⟨∑ z ∈ D, r z,?_,?_⟩
  · intro k h hk hh
    apply shift_tangent _ (Nat.cast_nonneg _) _ cap _ hk hh
    · exact sum_nonneg fun x hx => sub_nonneg.mpr (floor x hx)
    · exact fun z hz => sub_nonneg.mpr (lower z hz)
    intro z hz
    unfold T
    linarith only [price z hz]
  intro L t hL ht
  let p := fun z => 2*(lackIn F W z : ℝ)+r z
  let q' := fun z => 2*(lackIn F B z : ℝ)
  have hp (z) (hz : z ∈ D) : 0 ≤ p z := add_nonneg (by positivity) (non z hz)
  have hq (z) (_ : z ∈ D) : 0 ≤ q' z := by unfold q'; positivity
  have prod (z) (hz : z ∈ D) : ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧
      A-p z ≤ x ∧ C-q' z ≤ y ∧ x*y ≤ holes F W B := by
    obtain ⟨x,y,hx,hy,bx,by',bill⟩ := pairBound z hz
    exact ⟨x,y,hx,hy,by unfold p; rwa [← sub_sub],by',bill⟩
  have sum := rank_aggregate hL ht (Nat.cast_nonneg _) hp hq prod
  unfold p q' at sum
  rw [sum_add_distrib,← mul_sum,← Nat.cast_sum,← mul_sum,← Nat.cast_sum] at sum
  unfold holes at sum ⊢
  linarith only [sum]

end Erdos917