import Erdos917.RouteFail
import Erdos917.RouteRepeat

/-!
# Column omissions for a pair of potentially overlapping stars
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*}
  {N : Y → Finset X} {Q : J → Finset Y} {U : Finset X}
  {a : X → ℝ} {t r : ℕ} {k : ℝ}
  {P : I → Finset X} {M : Y → Finset X} {m : ℕ}
  {W : I → Bool → Spokes X t}

def hubs (W : I → Bool → Spokes X t) (i : I) (b : Bool) := (W i b).center

def leaves (W : I → Bool → Spokes X t) (i : I) (b : Bool) := (W i b).ends

noncomputable def skipCols [Fintype Y] (N : Y → Finset X)
    (s u : Spokes X t) : Finset Y :=
  if Overlap s u then univ else blankCols N s.ends univ ∪ blankCols N u.ends univ

noncomputable def omitAt [Fintype I] [Fintype Y] (N : Y → Finset X)
    (W : I → Bool → Spokes X t) (y : Y) :=
  univ.filter fun i => y ∈ skipCols N (W i true) (W i false)

theorem not_hit {s : Spokes X t} {x : X} (h : ¬s.hits x) :
    s.center ≠ x ∧ ∀ z, s.ends z ≠ x := by
  constructor
  · exact fun e => h ⟨0,by simpa only [Spokes.allRows,Fin.cons_zero] using e⟩
  · intro z e
    exact h ⟨z.succ,by simpa only [Spokes.allRows,Fin.cons_succ] using e⟩

theorem missed_price [Fintype Y] (hk : 0 ≤ k) (N : Y → Finset X) (s u : Spokes X t) :
    k*(skipCols N s u).card ≤
      k*(blankCols N s.ends univ).card + k*(blankCols N u.ends univ).card +
        repeatCost s u (k*Fintype.card Y) := by
  have h : 0 ≤ k*Fintype.card Y := by positivity
  by_cases bad : Overlap s u
  · rw [skipCols,if_pos bad,card_univ]
    exact (bad.price h).trans (le_add_of_nonneg_left (by positivity))
  · rw [skipCols,if_neg bad,← mul_add]
    apply le_trans _ (le_add_of_nonneg_right (repeat_nonneg h s u))
    apply mul_le_mul_of_nonneg_left _ hk
    exact_mod_cast card_union_le _ _

theorem skip_sum [Fintype I] [Fintype Y] (N : Y → Finset X) (W : I → Bool → Spokes X t) :
    (∑ y, (omitAt N W y).card) = ∑ i, (skipCols N (W i true) (W i false)).card := by
  simp only [omitAt,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← card_filter]
  congr 1
  ext
  simp


end Erdos917.ColumnElim
