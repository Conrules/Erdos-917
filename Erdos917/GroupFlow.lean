import Erdos917.InternalPrice
import Erdos917.ShoreCost

/-!
# Missing pairs directed into a union of vertex classes

A vertex on the third shore sees the first two anchors. Even
if it misses every other vertex outside the chosen classes, its
remaining missing pairs must be paid for inside those classes.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (F : SimpleGraph V) {a b x : V}
    {W B D : Finset V}

theorem missing_into (ab : a ≠ b) (keep : Disjoint W {a,b})
    (ax : F.Adj a x) (bx : F.Adj b x) :
    cost F 4 x + W.card ≤ (lackIn F W x : ℝ) + (Fintype.card V+2) := by
  have miss : Disjoint (absent F x) {a,b} := by
    simp only [Finset.disjoint_left,mem_absent,mem_insert,mem_singleton]
    rintro z h (rfl|rfl)
    · exact h ax.symm
    exact h bx.symm
  have pair := disjoint_union_left.mpr ⟨miss,keep⟩
  have top := card_le_univ ((absent F x ∪ W) ∪ {a,b})
  rw [card_union_of_disjoint pair,card_pair ab] at top
  have count := card_union_add_card_inter (absent F x) W
  have eq : absent F x ∩ W = W.filter (fun y => ¬ F.Adj x y) := by
    ext z
    simp [and_comm]
  rw [eq] at count
  have val : lack F x + W.card + 2 ≤ lackIn F W x + Fintype.card V := by
    change (absent F x).card + W.card + 2 ≤ (W.filter (fun y => ¬F.Adj x y)).card + _
    omega
  have cast : (lack F x : ℝ) + W.card + 2 ≤ (lackIn F W x : ℝ) + Fintype.card V := by
    exact_mod_cast val
  unfold cost
  linarith only [cast]

theorem flow_demand (ab : a ≠ b) (keep : Disjoint (D ∪ W ∪ B) {a,b})
    (dw : Disjoint D W) (db : Disjoint (D ∪ W) B)
    (seen : ∀ x ∈ D, F.Adj a x ∧ F.Adj b x) (d : ℝ) :
    (D.card : ℝ)*(d+W.card+B.card-(Fintype.card V+2)) +
      extraCost F D d + internalArcs F D ≤ (holes F D W : ℝ) + holes F D B := by
  have sum := sum_le_sum (s := D) fun x hx =>
    missing_into F ab keep (seen x hx).1 (seen x hx).2
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    ← Nat.cast_sum] at sum
  change (∑ x ∈ D, cost F 4 x) + (D.card : ℝ)*(D ∪ W ∪ B).card ≤
    (holes F D (D ∪ W ∪ B) : ℝ) + D.card*(Fintype.card V+2) at sum
  rw [card_union_of_disjoint db,card_union_of_disjoint dw,holes_disjoint F D db,
    holes_disjoint F D dw] at sum
  push_cast at sum
  rw [internalArcs,extraCost_eq]
  linarith only [sum]

theorem flow_budget (dw : Disjoint D W) (db : Disjoint (D ∪ W) B)
    (Y : Finset V) (sub : Y ⊆ W) (c : ℝ) :
    (holes F D W : ℝ) + holes F Y B + 4*W.card ≤ extraCost F W c + internalArcs F W +
      (W.card : ℝ)*(c-W.card) := by
  have pay : holes F W (D ∪ W ∪ B) ≤ holes F W univ :=
    holes_mono le_rfl (Subset.refl W) (subset_univ _)
  rw [holes_disjoint F W db,holes_disjoint F W dw,holes_reverse F W D] at pay
  have m := holes_mono (F := F) le_rfl sub (Subset.refl B)
  have sum : (holes F W univ : ℝ) + 4*W.card ≤ ∑ x ∈ W, cost F 4 x := by
    have eq : 4*(W.card : ℝ) = ∑ _x ∈ W, (4:ℝ) := by simp [mul_comm]
    rw [holes,Nat.cast_sum,eq,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    exact le_rfl
  rw [extraCost_eq,internalArcs]
  have cmp : (holes F D W : ℝ) + holes F W W + holes F W B ≤ holes F W univ := by
    exact_mod_cast pay
  have cmp' : (holes F Y B : ℝ) ≤ holes F W B := Nat.cast_le.mpr m
  linarith only [cmp,cmp',sum]

end Erdos917