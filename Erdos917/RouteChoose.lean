import Erdos917.RouteSelection

/-!
# Selecting a center and leaves with an additional cost on each occurrence
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} [Fintype X] [Fintype Y]
  {N : Y → Finset X} {Q : J → Finset Y} {U : Finset X}
  {a : X → ℝ} {t r : ℕ} {k : ℝ}

structure Spokes (X : Type*) (t : ℕ) where
  center : X
  ends : Fin t → X

def Spokes.allRows (s : Spokes X t) : Fin (t+1) → X := Fin.cons s.center s.ends

def Spokes.inPart (s : Spokes X t) (U : Finset X) :=
  s.center ∈ U ∧ ∀ z, s.ends z ∈ U

noncomputable def Spokes.fee (s : Spokes X t) (N : Y → Finset X) (w : X → X → ℝ)
    (k : ℝ) := k*(blankCols N s.ends univ).card + 2*(∑ z, w s.center (s.ends z))

noncomputable def drawFee (N : Y → Finset X) (a : X → ℝ) (w : X → X → ℝ)
    (k : ℝ) (t : ℕ) := k*remaining N a t univ + 2*t*meanAt a (fun u => meanAt a (w u))

theorem Law.choose_star (p : Law U a) (N : Y → Finset X)
    (w : X → X → ℝ) (k : ℝ) (t : ℕ) (f : X → ℝ) :
    ∃ s : Spokes X t, s.inPart U ∧
      s.fee N w k + (∑ z, f (s.allRows z)) ≤ drawFee N a w k t + (t+1:ℕ)*meanAt a f := by
  obtain ⟨x,hx,e⟩ := p.le_mean (fun x => 2*t*meanAt a (w x) + f x)
  rw [meanAt_add,meanAt_mul] at e
  obtain ⟨F,hF,c⟩ := p.select N (fun u => 2*w x u + f u) k t univ
  rw [meanAt_add,meanAt_mul,sum_add_distrib,← mul_sum] at c
  refine ⟨⟨x,F⟩,⟨hx,hF⟩,?_⟩
  simp only [Spokes.fee,Spokes.allRows,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
    drawFee,Nat.cast_add,Nat.cast_one]
  linarith only [c,e]


end Erdos917.ColumnElim
