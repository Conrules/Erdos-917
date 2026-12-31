import Erdos917.ProfileOmissions

/-!
# The sum of all center errors, including missing original marks
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph ColumnElim

variable {V : Type*} {G : SimpleGraph V} {A B C O : Finset V} {x y : V}
  {f : V → Fin 5} {r μ g : ℕ}
  {seen large : B → Prop} {b : B} {a : A}
  {E : B → Prop} {R : Finset V} {M : B → Finset A}
  {F : B → A → V → Fin 5}

theorem Palette.summed_loss (p : Palette G A B C r seen M F) :
    (∑ z : C, missedMarks (adjCols G A B) (keep G seen F M z)) ≤
      (C.card:ℝ)*missedMarks (adjCols G A B) M + B.card*((A.card:ℝ)*r) := by
  unfold missedMarks
  rw [sum_comm, Finset.mul_sum]
  have tot : (B.card:ℝ)*((A.card:ℝ)*r) = ∑ _ : B, (A.card:ℝ)*r := by
    rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  rw [tot,← sum_add_distrib]
  apply sum_le_sum
  intro b _
  have h := p.column_loss b
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at h ⊢
  linarith only [h]

theorem Palette.keep_ok (p : Palette G A B C r seen M F) {z : C}
    (sb : seen b) (hz : z ∈ adjCols G C B b) (ha : a ∈ keep G seen F M z b) :
    a ∈ M b ∧ G.Adj a.val b.val ∧ F b a z.val = 2 := by
  obtain ⟨ha,ok⟩ := mem_filter.mp ha
  refine ⟨ha,near_iff.mp (p.sub b ha),?_⟩
  by_contra val
  apply ok
  rw [errors,if_pos sb]
  exact mem_filter.mpr ⟨hz,val⟩

end Erdos917.Profile
