import Erdos917.RootedPrivate

/-!
# Counting ordered pairs that single out a common neighbor
-/

namespace Erdos917.Rooted
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {H U S : Finset V} {v a : V} {k : ℕ}


noncomputable def hits (G : SimpleGraph V) (H : Finset V) (v a y : V) : ℝ :=
  ∑ x ∈ H, ∑ z ∈ H, if Sole G v a x z y then (1:ℝ) else 0

theorem volume_bound (G : SimpleGraph V) (v a y : V) (sub : S ⊆ H) :
    volume (Compare G v a y) S ≤ S.card + hits G H v a y := by
  have one (x : V) :
      ((near (Compare G v a y) S x).card : ℝ) ≤
        1 + ∑ z ∈ H, if Sole G v a x z y then (1:ℝ) else 0 := by
    let U := H.filter fun z => Sole G v a x z y
    have inc : near (Compare G v a y) S x ⊆ insert x U := by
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

theorem hits_bound (h : TraceBound G (within G U a) k) (H : Finset V) (v : V) :
    ∑ y ∈ U, hits G H v a y ≤ (H.card : ℝ)^2*k := by
  have one (x z : V) :
      (∑ y ∈ U, if Sole G v a x z y then (1:ℝ) else 0) ≤ k := by
    rw [sum_boole]
    exact Nat.cast_le.mpr (sole_bound h v x z)
  unfold hits
  rw [sum_comm]
  calc
    _ ≤ ∑ _x ∈ H, ∑ _z ∈ H, (k:ℝ) := by
      refine sum_le_sum fun x _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun z _ => one x z
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring

end Erdos917.Rooted
