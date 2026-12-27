import Erdos917.OutsidePins

/-!
# Counting private selections on one side of the rectangle
-/

namespace Erdos917.Avoiding
open Finset SimpleGraph EdgeRows Rooted
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {H S Y B : Finset V} {k m : ℕ}

theorem sole_pair_bound (h : TraceBound G Y k) (x z : V) :
    (Y.filter fun y => SolePair G Y x z y).card ≤ k := by
  apply h _ (filter_subset _ _)
  intro y hy
  obtain ⟨_,_,_,_,q,yq,one⟩ := mem_filter.mp hy
  refine ⟨q,yq,?_⟩
  intro u hu
  obtain ⟨mem,_,xu,zu,_⟩ := mem_filter.mp hu
  exact one u mem xu zu

noncomputable def singles (G : SimpleGraph V) (H : Finset V) (Y : Finset V) (y : V) : ℝ :=
  ∑ x ∈ H, ∑ z ∈ H, if SolePair G Y x z y then (1:ℝ) else 0

theorem related_bound (G : SimpleGraph V) (Y : Finset V) (y : V) (sub : S ⊆ H) :
    volume (Related G Y y) S ≤ S.card + singles G H Y y := by
  have one (x : V) :
      ((near (Related G Y y) S x).card : ℝ) ≤
        1 + ∑ z ∈ H, if SolePair G Y x z y then (1:ℝ) else 0 := by
    let U := H.filter fun z => SolePair G Y x z y
    have inc : near (Related G Y y) S x ⊆ insert x U := by
      intro z hz
      obtain ⟨hs,eq|test⟩ := mem_filter.mp hz
      · exact mem_insert.mpr (.inl eq.symm)
      exact mem_insert.mpr (.inr (mem_filter.mpr ⟨sub hs,test⟩))
    have le := (card_le_card inc).trans (card_insert_le x U)
    rw [sum_boole,add_comm]
    exact_mod_cast le
  have bound := sum_le_sum (s := S) fun x _ => one x
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at bound
  apply bound.trans
  exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg sub (fun x _ _ =>
    sum_nonneg fun z _ => by split <;> norm_num))

theorem singles_bound (h : TraceBound G Y k) (H : Finset V) :
    ∑ y ∈ Y, singles G H Y y ≤ (H.card : ℝ)^2*k := by
  have one (x z : V) :
      (∑ y ∈ Y, if SolePair G Y x z y then (1:ℝ) else 0) ≤ k := by
    rw [sum_boole]
    exact Nat.cast_le.mpr (sole_pair_bound h x z)
  unfold singles
  rw [sum_comm]
  calc
    _ ≤ ∑ _x ∈ H, ∑ _z ∈ H, (k:ℝ) := by
      refine sum_le_sum fun x _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun z _ => one x z
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring

theorem target_moment (left : Limit G B H m) (right : TraceBound G Y k) :
    (∑ y ∈ Y, ((targets G H Y B y).card : ℝ)^2) ≤
      m*((Y.card : ℝ)*H.card + (H.card : ℝ)^2*k) := by
  have one (y : V) (_ : y ∈ Y) :
      ((targets G H Y B y).card : ℝ)^2 ≤ m*((H.card : ℝ) + singles G H Y y) := by
    apply (targets_square left _ _).trans
    have sub : targets G H Y B y ⊆ H := filter_subset _ _
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact (related_bound G Y y sub).trans (add_le_add (Nat.cast_le.mpr (card_le_card sub)) le_rfl)
  have b := sum_le_sum one
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at b
  exact b.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (singles_bound right H)) (Nat.cast_nonneg _))

end Erdos917.Avoiding
