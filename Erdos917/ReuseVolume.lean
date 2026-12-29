import Erdos917.ReuseTuples

/-!
# An upper bound for the total number of retained rows
-/

namespace Erdos917.Reuse
open SimpleGraph Finset
open scoped Classical

open Draw Avoiding TraceFit EdgeRows Rooted

variable {V I : Type*} {G : SimpleGraph V} {X Y : Finset V}
  {P : V → V → Prop} {m k t : ℕ} {D : ℝ}


theorem conflict_volume {S : Finset V} (G : SimpleGraph V) (Y : Finset V)
    (y : V) (f : I → V) (sub : S ⊆ X) :
    volume (Linked G Y y f) S ≤ S.card + conflicts G X Y y f := by
  have one (x : V) :
      ((near (Linked G Y y f) S x).card:ℝ) ≤
        1 + ∑ z ∈ X, hits (pool G Y x z) y f := by
    let U := X.filter fun z => y ∈ pool G Y x z ∧ ∀ i, f i ∈ pool G Y x z
    have inc : near (Linked G Y y f) S x ⊆ insert x U := by
      intro z hz
      obtain ⟨hs,eq|test⟩ := mem_filter.mp hz
      · exact mem_insert.mpr (.inl eq.symm)
      exact mem_insert.mpr (.inr (mem_filter.mpr ⟨sub hs,test⟩))
    have le := (card_le_card inc).trans (card_insert_le x U)
    unfold hits
    rw [sum_boole,add_comm]
    exact_mod_cast le
  have bound := sum_le_sum (s := S) fun x _ => one x
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at bound
  apply bound.trans
  unfold conflicts hits
  exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg sub (fun x _ _ =>
    sum_nonneg fun z _ => by split <;> norm_num))

theorem linearize {a b c : ℝ} (c0 : 0 ≤ c) (a0 : 0 ≤ a)
    (h : b^2 ≤ a*(b+c)) : b ≤ a+c := by
  by_contra! big
  have p : 0 < b := (add_nonneg a0 c0).trans_lt big
  linarith only [h,mul_lt_mul_of_pos_right big p,
    mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right c0) big.le) c0]

theorem row_limit (left : Residual G X P m) (Y : Finset V) (y : V) (f : I → V) :
    ((rows G X Y P y f).card:ℝ) ≤ m * hits Y y f + conflicts G X Y y f := by
  have nonneg : 0 ≤ conflicts G X Y y f := by
    unfold conflicts hits
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
  by_cases valid : y ∈ Y ∧ ∀ i, f i ∈ Y
  · rw [hits,if_pos valid,mul_one]
    exact linearize nonneg (Nat.cast_nonneg _) ((shared_square left Y y f).trans
      (mul_le_mul_of_nonneg_left (conflict_volume G Y y f (filter_subset _ _)) (Nat.cast_nonneg _)))
  have empty : rows G X Y P y f = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨_,_,_,one,more⟩ := mem_filter.mp hx
    exact valid ⟨(mem_filter.mp one).1,fun i => (mem_filter.mp (more i)).1⟩
  simpa [empty,hits,valid] using nonneg

theorem all_rows [Fintype V] (I : Type*) [Fintype I] (left : Residual G X P m)
    (right : TraceBound G Y k) :
    (∑ y ∈ Y, ∑ f : I → V, ((rows G X Y P y f).card:ℝ)) ≤
      m*(Y.card:ℝ)^(Fintype.card I+1) + (X.card:ℝ)^2*(k:ℝ)^(Fintype.card I+1) := by
  have h := sum_le_sum (s:=Y) fun y _ =>
    sum_le_sum (s:=univ) fun (f : I → V) _ => row_limit left Y y f
  simp only [sum_add_distrib,← mul_sum] at h
  rw [hit_sum I Y (Subset.refl Y)] at h
  exact h.trans (add_le_add le_rfl (count_conflicts I right X))

end Erdos917.Reuse
