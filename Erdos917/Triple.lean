import Erdos917.SecondCost
import Erdos917.Mass
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Four-cliques around a triangle

All degrees now use shift four. This absorbs the losses in the
finite clique inequality and the small-shore exceptions.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c w x y : V}

structure AnchorTriple (F : SimpleGraph V) (a b c : V) : Prop where
  ab : F.Adj a b
  ac : F.Adj a c
  bc : F.Adj b c

theorem AnchorTriple.swap (t : AnchorTriple F a b c) : AnchorTriple F a c b :=
  ⟨t.ac,t.ab,t.bc.symm⟩

theorem AnchorTriple.flip (t : AnchorTriple F a b c) : AnchorTriple F b a c :=
  ⟨t.ab.symm,t.bc,t.ac⟩

theorem AnchorTriple.rotate (t : AnchorTriple F a b c) : AnchorTriple F b c a :=
  ⟨t.bc,t.ab.symm,t.ac.symm⟩

def fourAt (a b c w : V) : Fin 4 → V
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => w

theorem fourAt_clique (t : AnchorTriple F a b c) (aw : F.Adj a w) (bw : F.Adj b w)
    (cw : F.Adj c w) :
    ∀ i j, i ≠ j → F.Adj (fourAt a b c w i) (fourAt a b c w j) := by
  intro i j ne
  fin_cases i <;> fin_cases j <;>
    first | exact (ne rfl).elim | exact t.ab | exact t.ac | exact t.bc
          | exact t.ab.symm | exact t.ac.symm | exact t.bc.symm
          | exact aw | exact bw | exact cw | exact aw.symm | exact bw.symm | exact cw.symm

variable [Fintype V]

noncomputable def common3 (F : SimpleGraph V) (a b c : V) :=
  univ.filter fun w => F.Adj a w ∧ F.Adj b w ∧ F.Adj c w

@[simp] theorem mem_common3 : w ∈ common3 F a b c ↔ F.Adj a w ∧ F.Adj b w ∧ F.Adj c w :=
  by simp [common3]

theorem common3_rotate (F : SimpleGraph V) (a b c : V) :
    common3 F b c a = common3 F a b c := by ext; simp only [mem_common3]; tauto

theorem common3_swap (F : SimpleGraph V) (a b c : V) :
    common3 F a c b = common3 F a b c := by ext; simp only [mem_common3]; tauto

theorem AnchorTriple.four_cost (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) (aw : F.Adj a w) (bw : F.Adj b w)
    (cw : F.Adj c w) :
    1.6 * Fintype.card V ≤ cost F 4 a + cost F 4 b + cost F 4 c + cost F 4 w := by
  have pay := retained_four_cost crit nar le (fourAt_clique t aw bw cw)
  rw [Fin.sum_univ_four] at pay
  change 8 * Fintype.card V ≤ 5 * (lack F a + lack F b + lack F c + lack F w) + 44 at pay
  have h : 8 * (Fintype.card V : ℝ) ≤
      5 * ((lack F a : ℝ) + lack F b + lack F c + lack F w) + 44 := by exact_mod_cast pay
  unfold cost
  linarith only [h]

theorem AnchorTriple.internal_cost (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G)
    (hx : x ∈ shore F a b c) (hy : y ∈ shore F a b c) (xy : F.Adj x y) :
    1.6 * Fintype.card V ≤ cost F 4 b + cost F 4 c + cost F 4 x + cost F 4 y := by
  have ex := ((mem_shore F).mp hx).2.2
  have ey := ((mem_shore F).mp hy).2.2
  exact (show AnchorTriple F b c x from ⟨t.bc,ex.1,ex.2⟩).four_cost crit nar le ey.1 ey.2 xy

end Erdos917
