import Erdos917.Core
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Odd cycles as critical graphs

Alternating the two colors in cyclic order starting at x leaves
only the edge from the predecessor of x to x as a possible conflict.
-/

namespace Erdos917.Construction
open SimpleGraph

variable {n : ℕ}

def alternate (x v : Fin (n+3)) : Fin 2 := ⟨(v-x).val % 2, Nat.mod_lt _ (by decide)⟩

theorem alternate_step {x u v : Fin (n+3)} (e : u-v = 1)
    (he : alternate x u = alternate x v) : u = x ∧ v = x-1 := by
  have step : u-x = (v-x)+1 := by
    rw [sub_eq_iff_eq_add.mp e]
    rw [add_sub_assoc,add_comm (1 : Fin (n+3))]
  have h := congrArg Fin.val he
  change (u-x).val % 2 = (v-x).val % 2 at h
  rw [step,Fin.val_add_one] at h
  split at h
  · next last =>
    have zero : u-x = 0 := by
      apply Fin.ext
      rw [step,Fin.val_add_one,if_pos last]
      rfl
    have ux := sub_eq_zero.mp zero
    refine ⟨ux,?_⟩
    rw [← ux,sub_eq_iff_eq_add.mp e]
    rw [add_comm (1 : Fin (n+3)),add_sub_cancel_right]
  omega

theorem alternate_off {x y : Fin (n+3)} (e : x-y = 1) :
    ProperOff (cycleGraph (n+3)) x y (alternate x) := by
  have pred : y = x-1 := by rw [sub_eq_iff_eq_add.mp e,add_comm (1 : Fin (n+3)),add_sub_cancel_right]
  intro u v adj eq
  rw [pred,Sym2.eq_iff]
  rcases cycleGraph_adj.mp adj with uv | vu
  · exact Or.inl (alternate_step uv eq)
  exact Or.inr (alternate_step vu eq.symm).symm

theorem odd_cycle (h : Odd (n+3)) : EdgeCritical (cycleGraph (n+3)) 2 := by
  refine ⟨⟨cycleGraph.tricoloring _ (by omega)⟩,?_,?_⟩
  · intro h2
    have bound := h2.chromaticNumber_le
    rw [chromaticNumber_cycleGraph_of_odd _ (by omega) h] at bound
    have : (3 : ℕ) ≤ 2 := by exact_mod_cast bound
    omega
  intro x y adj
  apply colorable_delete_iff.mpr
  rcases cycleGraph_adj.mp adj with xy | yx
  · exact ⟨_,alternate_off xy⟩
  exact ⟨_,(alternate_off yx).flip⟩

theorem cycle_live (v : Fin (n+3)) : ∃ u, (cycleGraph (n+3)).Adj v u :=
  ⟨v+1,cycleGraph_adj.mpr (Or.inr (by rw [add_sub_cancel_left]))⟩

end Erdos917.Construction