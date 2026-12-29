import Erdos917.ReuseShared

/-!
# Counting repeated conflicts over all tuples
-/

namespace Erdos917.Reuse
open SimpleGraph Finset
open scoped Classical

open Draw Avoiding TraceFit EdgeRows Rooted

variable {V I : Type*} {G : SimpleGraph V} {X Y : Finset V}
  {P : V → V → Prop} {m k t : ℕ} {D : ℝ}


noncomputable def hits (W : Finset V) (y : V) (f : I → V) : ℝ :=
  if y ∈ W ∧ ∀ i, f i ∈ W then 1 else 0

theorem tuple_sum [Fintype V] (I : Type*) [Fintype I] (W : Finset V) :
    (∑ f : I → V, if ∀ i, f i ∈ W then (1:ℝ) else 0) = (W.card:ℝ)^Fintype.card I := by
  let g (_ : I) (v : V) := if v ∈ W then (1:ℝ) else 0
  have eq (f : I → V) :
      (if ∀ i, f i ∈ W then (1:ℝ) else 0) = ∏ i, g i (f i) := by
    simp only [g,Fintype.prod_boole]
  simp_rw [eq]
  rw [← Fintype.prod_sum g]
  simp [g]

theorem hit_sum [Fintype V] (I : Type*) [Fintype I] (W : Finset V) (sub : W ⊆ Y) :
    ∑ y ∈ Y, ∑ f : I → V, hits W y f = (W.card:ℝ)^(Fintype.card I+1) := by
  have one (y : V) : ∑ f : I → V, hits W y f =
      if y ∈ W then (W.card:ℝ)^Fintype.card I else 0 := by
    by_cases hy : y ∈ W
    · simpa [hits,hy] using tuple_sum I W
    simp [hits,hy]
  have eq : Y.filter (fun y => y ∈ W) = W := by
    ext y
    exact mem_filter.trans (and_iff_right_of_imp (fun h => sub h))
  simp_rw [one]
  rw [← sum_filter,eq,sum_const,nsmul_eq_mul,pow_succ',mul_comm]

noncomputable def conflicts (G : SimpleGraph V) (X Y : Finset V) (y : V) (f : I → V) : ℝ :=
  ∑ x ∈ X, ∑ z ∈ X, hits (pool G Y x z) y f

theorem count_conflicts [Fintype V] (I : Type*) [Fintype I] (right : TraceBound G Y k)
    (X : Finset V) :
    ∑ y ∈ Y, ∑ f : I → V, conflicts G X Y y f ≤
      (X.card:ℝ)^2 * (k:ℝ)^(Fintype.card I+1) := by
  let g (x z : V) (y : V) (f : I → V) := hits (pool G Y x z) y f
  have eq (y : V) : ∑ f : I → V, conflicts G X Y y f =
      ∑ x ∈ X, ∑ z ∈ X, ∑ f, g x z y f := by
    unfold conflicts
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp_rw [eq]
  rw [sum_comm]
  calc
    _ ≤ ∑ _x ∈ X, ∑ _z ∈ X, (k:ℝ)^(Fintype.card I+1) := by
      refine sum_le_sum fun x _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun z _ => ?_
      unfold g
      rw [hit_sum I (pool G Y x z) (Y:=Y) (filter_subset _ _)]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (sole_pair_bound right x z)) _
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring

end Erdos917.Reuse
