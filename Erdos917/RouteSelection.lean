import Erdos917.RouteAverage

/-!
# Selecting leaves by the expected number of uncovered columns
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} [Fintype X]
  {N : Y → Finset X} {Q : J → Finset Y} {U : Finset X}
  {a : X → ℝ} {t r : ℕ} {k : ℝ}

noncomputable def blankCols (N : Y → Finset X) (F : Fin t → X) (S : Finset Y) :=
  S.filter fun y => ∀ z, F z ∉ N y

omit [Fintype X] in
theorem insert_leaf (N : Y → Finset X) (F : Fin t → X) (x : X) (S : Finset Y) :
    blankCols N (Fin.cons x F : Fin (t+1) → X) S =
      blankCols N F (S.filter fun y => x ∉ N y) := by
  ext y
  simp only [blankCols,mem_filter,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,and_assoc]

theorem Law.select (p : Law U a) (N : Y → Finset X) (cost : X → ℝ) (k : ℝ)
    (t : ℕ) (S : Finset Y) :
    ∃ F : Fin t → X, (∀ z, F z ∈ U) ∧
      k*(blankCols N F S).card + ∑ z, cost (F z) ≤
        k*remaining N a t S + t*meanAt a cost := by
  induction t generalizing S with
  | zero =>
    refine ⟨Fin.elim0,fun i => Fin.elim0 i,?_⟩
    have e : blankCols N (Fin.elim0 : Fin 0 → X) S = S := by
      ext
      simp [blankCols]
    simp [e,remaining]
  | succ t ih =>
    let next (x : X) := remaining N a t (S.filter fun y => x ∉ N y)
    obtain ⟨x,hx,small⟩ := p.le_mean (fun x => k * next x + cost x)
    rw [meanAt_add,meanAt_mul,show meanAt a next = _ from miss_step N a t S] at small
    obtain ⟨F,hF,le⟩ := ih (S.filter fun y => x ∉ N y)
    refine ⟨(Fin.cons x F : Fin (t+1) → X),?_,?_⟩
    · simpa only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ] using And.intro hx hF
    · rw [insert_leaf,Fin.sum_univ_succ,Fin.cons_zero,Nat.cast_succ]
      simp only [Fin.cons_succ]
      unfold next at small
      linarith only [le,small]


end Erdos917.ColumnElim
