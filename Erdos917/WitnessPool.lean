import Erdos917.WitnessCommon
import Erdos917.GroupFlow

/-!
# Count the missing pairs from the witness image into the third class
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y : V}
    {A T X D P : Finset V} {p : V → V} {α β d k t h L H r : ℝ}

omit [Fintype V] in
theorem PrivateBatch.missing_targets (s : PrivateBatch G F a A T X p) (le : F ≤ G) :
    (X.card:ℝ)*T.card ≤ (holes F (X.image p) T:ℝ)+X.card := by
  have point (x) (hx : x ∈ X) : T.card ≤ lackIn F T (p x) + 1 := by
    have one : T.filter (F.Adj (p x)) ⊆ {x} := by
      intro z hz
      obtain ⟨hz,xz⟩ := mem_filter.mp hz
      exact mem_singleton.mpr (s.only x hx z hz (le xz.symm))
    have top := card_le_card one
    rw [card_singleton] at top
    have sum : (T.filter (F.Adj (p x))).card + lackIn F T (p x) = T.card :=
      card_filter_add_card_filter_not (F.Adj (p x))
    omega
  have full := sum_le_sum point
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul,mul_one] at full
  rw [holes,sum_image s.inj]
  exact_mod_cast full

omit [Fintype V] in
theorem PrivateBatch.image_floor (s : PrivateBatch G F a A T X p)
    (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (seen : ∀ x ∈ X, F.Adj b (p x)) :
    (X.card:ℝ)^2/3 ≤ holes F (X.image p) (X.image p) := by
  have all (z) (hz : z ∈ X.image p) : F.Adj b z := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact seen x hx
  have pay := pair.sparse_three crit le all
  unfold SparseLevel at pay
  rw [card_image_iff.mpr s.inj] at pay
  push_cast at pay
  linarith only [pay]

theorem PrivateBatch.image_deficit (s : PrivateBatch G F a A T X p)
    (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (seen : ∀ x ∈ X, F.Adj b (p x)) (sep : Disjoint D A)
    (away : Disjoint D (X.image p)) (budget : extraCost F (X.image p) β ≤ H) :
    (holes F (X.image p) D:ℝ)+(X.card:ℝ)^2/3 ≤
      H+X.card*(β-T.card) := by
  have ds : Disjoint (D ∪ X.image p) T :=
    disjoint_union_left.mpr ⟨sep.mono_right s.targets.sub,s.sep.symm.mono_right s.targets.sub⟩
  have bill := flow_budget F away ds (X.image p) (Subset.refl _) β
  rw [holes_reverse F D,internalArcs,card_image_iff.mpr s.inj] at bill
  linarith only [bill,budget,s.missing_targets le,s.image_floor crit pair le seen,
    Nat.cast_nonneg (α:=ℝ) X.card]

theorem PrivateBatch.image_charge (s : PrivateBatch G F a A T X p)
    (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (seen : ∀ x ∈ X, F.Adj b (p x))
    {u f : ℝ}
    (cap : ∀ x y, G.Adj x y → ((EdgeRows.link F x y).card:ℝ)+u ≤ (1-f)*Fintype.card V)
    (small : f ≤ 1) (left : extraCost F X α ≤ L) (right : extraCost F (X.image p) β ≤ H) :
    X.card*(u+f*(Fintype.card V+2)+T.card-α-β)+(X.card:ℝ)^2/3 ≤ L+H := by
  rw [extraCost_eq] at left right
  rw [card_image_iff.mpr s.inj] at right
  linarith only [s.image_price le cap small,s.image_floor crit pair le seen,left,right]

end Erdos917
