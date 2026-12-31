import Erdos917.GradeLoss

/-!
# A positive-part bound from the freedom to restrict the columns
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y] {M N : Y → Finset X} {A : Y → Prop}
  {p j n m g : ℕ} {t w J D : ℝ}

/-- D includes the uniform price allowance and twice the number of
uncertified edges. It may vary with the choice of a center. -/
def Allows (N : Y → Finset X) (A : Y → Prop) (w J D : ℝ) : Prop :=
  ∃ (M : Y → Finset X) (p j n m g : ℕ),
    (∀ y, M y ⊆ N y) ∧ Subtest M A p j n m ∧
    (p:ℝ) ≤ w*Fintype.card X ∧ (j:ℝ) ≤ J*Fintype.card X ∧
    1 ≤ g ∧ allowance (Fintype.card X) g n m + 2*missedMarks N M ≤ D

theorem Allows.positive (h : Allows N A w J D)
    (ha : 0 < Fintype.card X) (hb : Fintype.card Y ≤ Fintype.card X)
    (ww : w ≤ 1) (jj : J ≤ 2) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    (∑ y, if A y then max (gain N t w y) 0 else 0) ≤
      t^2*J*(Fintype.card X:ℝ)^2 + D := by
  obtain ⟨M,p,j,n,m,g,sub,k,lp,rp,hg,b⟩ := h
  let S := univ.filter (fun y => A y ∧ 0 ≤ gain N t w y)
  have ok : ∀ y ∈ S, A y := fun _ hy => (mem_filter.mp hy).2.1
  have fee := k.loss sub ha hb hg lp ww rp jj t0 t1 S ok
  have eq : (∑ y, if A y then max (gain N t w y) 0 else 0) =
      ∑ y ∈ S, gain N t w y := by
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro y _
    by_cases ay : A y
    · rcases le_or_gt 0 (gain N t w y) with lo|hi
      · simp [ay,lo]
      · simp [ay,hi.not_ge,hi.le]
    · simp [ay]
  rw [eq]
  linarith only [fee,b]


end Erdos917.ColumnElim
