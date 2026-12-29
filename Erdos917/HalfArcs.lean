import Erdos917.WeightedArcs
import Erdos917.LocalTangent

/-!
# Charging all the arcs except those within a selected set
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {A I T : Finset V}
    {b : V → Fin 5} {e : V → ℝ} {B r : ℝ}

theorem binary_arcs_bound (le : F ≤ G) (col : BinaryOn G A b) (sub : T ⊆ A) :
    2*internalArcs F T ≤ (T.card : ℝ)^2 := by
  have law : Concentration.Prices F (fun _ => 0) T 0 T.card := by
    refine ⟨fun _ _ => le_rfl,fun _ _ _ _ _ => by norm_num,?_,?_⟩
    · intro x hx y hy z hz xy xz yz
      exact (col.no_third (sub hx) (sub hy) (sub hz) (le xy) (le yz) (le xz)).elim
    intro x hx y hy z hz t ht xy xz xt yz
    exact (col.no_third (sub hx) (sub hy) (sub hz) (le xy) (le yz) (le xz)).elim
  simpa using law.arcs

theorem selected_arc_sum (F : SimpleGraph V) (sub : T ⊆ A) :
    (∑ x ∈ A, ∑ y ∈ A, if x ∈ T ∧ y ∈ T then edgeEntry F x y else 0) =
      internalArcs F T := by
  have filt : A.filter (· ∈ T) = T := by
    ext z
    exact mem_filter.trans ⟨And.right,fun h => ⟨sub h,h⟩⟩
  have row (x : V) :
      (∑ y ∈ A, if x ∈ T ∧ y ∈ T then edgeEntry F x y else 0) =
      if x ∈ T then ∑ y ∈ T, edgeEntry F x y else 0 := by
    by_cases hx : x ∈ T
    · simp only [hx,true_and,if_true,← sum_filter,filt]
    simp [hx]
  simp only [row,← sum_filter,filt,edgeEntry_sum,internal_degree_sum]

theorem weighted_arc_sum (F : SimpleGraph V) (e : V → ℝ) (A : Finset V) :
    (∑ x ∈ A, ∑ y ∈ A, (e x+e y)*edgeEntry F x y) =
      ∑ x ∈ A, 2*((A.filter (F.Adj x)).card : ℝ)*e x := by
  have flip : (∑ x ∈ A, ∑ y ∈ A, e y*edgeEntry F x y) =
      ∑ x ∈ A, ∑ y ∈ A, e x*edgeEntry F x y := by
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    unfold edgeEntry
    rw [adj_comm]
  simp only [add_mul,sum_add_distrib]
  rw [flip,← sum_add_distrib]
  simp only [← mul_sum,edgeEntry_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem outside_arc_bound (sub : T ⊆ A) (non : ∀ x ∈ A, 0 ≤ e x)
    (deg : ∀ x ∈ A, 2*((A.filter (F.Adj x)).card : ℝ) ≤ B)
    (price : ∀ x ∈ A, ∀ y ∈ A, F.Adj x y → ¬(x ∈ T ∧ y ∈ T) → r ≤ e x+e y) :
    r*(internalArcs F A-internalArcs F T) ≤ B*(∑ x ∈ A, e x) := by
  have row (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ A) :
      r*(edgeEntry F x y-(if x ∈ T ∧ y ∈ T then edgeEntry F x y else 0)) ≤
        (e x+e y)*edgeEntry F x y := by
    unfold edgeEntry
    by_cases xy : F.Adj x y
    · rw [if_pos xy]
      split
      · rw [sub_self,mul_zero,mul_one]; exact add_nonneg (non x hx) (non y hy)
      next out => simpa using price x hx y hy xy out
    simp [xy]
  have agg := sum_le_sum fun x hx => sum_le_sum (row x hx)
  rw [weighted_arc_sum] at agg
  have eq : (∑ x ∈ A, ∑ y ∈ A, edgeEntry F x y) = internalArcs F A := by
    simp only [edgeEntry_sum,internal_degree_sum]
  simp only [← mul_sum,sum_sub_distrib,eq,selected_arc_sum F sub] at agg
  rw [mul_sum]
  exact agg.trans (sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (deg x hx) (non _ hx))

end Erdos917
