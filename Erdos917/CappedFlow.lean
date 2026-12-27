import Erdos917.GroupFlow

/-!
# Counting internal neighbors only up to the demand of a row

For a vertex in X, internal neighbors of W pay for its missing pairs
to D. Charging more than the number of missing pairs would waste part
of the endpoint estimate. The truncated count admits two upper bounds.
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] (F : SimpleGraph V) {W D X : Finset V}
    {c T U H : ℝ}

omit [Fintype V] in
noncomputable def truncated (F : SimpleGraph V) (W D : Finset V) (x : V) : ℝ :=
  min ((W.filter (F.Adj x)).card : ℝ) (lackIn F D x : ℝ)

omit [Fintype V] in
theorem truncated_cap (W D : Finset V) (x : V) : truncated F W D x ≤ D.card :=
  (min_le_right _ _).trans (Nat.cast_le.mpr (card_filter_le _ _))

theorem demand_cap (dis : Disjoint W D) (size : (W.card : ℝ) ≤ c) {x : V}
    (floor : c ≤ cost F 4 x) :
    (lackIn F D x : ℝ) ≤ truncated F W D x + (cost F 4 x-c) + (c-W.card) := by
  have union : W.filter (fun y => ¬F.Adj x y) ∪ D.filter (fun y => ¬F.Adj x y) ⊆ absent F x := by
    intro y hy
    rcases mem_union.mp hy with h | h <;> exact (mem_absent F).mpr (mem_filter.mp h).2
  have raw := card_le_card union
  rw [card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _))] at raw
  have miss : (lackIn F W x : ℝ) + lackIn F D x ≤ (lack F x : ℝ) := by
    exact_mod_cast raw
  have eq : ((W.filter (F.Adj x)).card : ℝ) + lackIn F W x = W.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := W) (F.Adj x)
  unfold truncated
  rcases le_total ((W.filter (F.Adj x)).card : ℝ) (lackIn F D x : ℝ) with le | le
  · rw [min_eq_left le]
    unfold cost
    linarith only [miss,eq]
  rw [min_eq_right le]
  linarith only [size,floor]

theorem truncated_price (D : Finset V) (floor : ∀ x ∈ W, c ≤ cost F 4 x)
    (pay : ∀ x ∈ W, ∀ y ∈ W, F.Adj x y → T ≤ cost F 4 x-c+(cost F 4 y-c))
    {x : V} (hx : x ∈ W) :
    T*truncated F W D x ≤ D.card*(cost F 4 x-c)+extraCost F W c := by
  have now : 0 ≤ extraCost F W c := sum_nonneg fun p hp => sub_nonneg.mpr (floor _ hp)
  have left : (T-(cost F 4 x-c))*truncated F W D x ≤ extraCost F W c := by
    rcases le_total 0 (T-(cost F 4 x-c)) with pos | neg
    · have step := sum_le_sum (s := W.filter (F.Adj x)) (fun y hy =>
        sub_le_iff_le_add'.mpr (pay _ hx y (mem_filter.mp hy).1 (mem_filter.mp hy).2))
      have sub : (∑ y ∈ W.filter (F.Adj x), (cost F 4 y-c)) ≤ extraCost F W c :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun y hy _ => sub_nonneg.mpr (floor _ hy))
      rw [sum_const,nsmul_eq_mul,mul_comm] at step
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) pos).trans (step.trans sub)
    have non : 0 ≤ truncated F W D x := by unfold truncated; positivity
    exact (mul_nonpos_of_nonpos_of_nonneg neg non).trans now
  linarith only [left,mul_le_mul_of_nonneg_right (truncated_cap F W D x)
    (sub_nonneg.mpr (floor x hx))]

end Erdos917