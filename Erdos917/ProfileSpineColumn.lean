import Erdos917.ProfileSpineVisits
import Erdos917.ProfileTerminalChoice

/-!
# Charging neighbors of the chosen last vertex
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L T : Finset V} {u v x y z p b : V}
  {r k d i j ℓ t h n : ℕ} {q β : ℝ} {w : ℕ → V} {f : V → Fin 5}

theorem Spine.B_sum (a : Spine G B C y b ℓ w)
    (s : Parts G A B C O q β r) (few : (hits G (before G B C y ℓ) z).card ≤ t) :
    (∑ i ∈ range (ℓ+1), (hits G B (w i)).card) + (hits G B z).card ≤ 2*B.card + t := by
  let F := fun u => ((range (ℓ+1)).filter fun i => G.Adj u (w i)).card
  let P := fun u => Earlier G (B ∪ C) y ℓ u ∧ G.Adj u z
  have each (u : V) (um : u ∈ B) :
      F u + (if G.Adj u z then 1 else 0) ≤ 2 + (if P u then 1 else 0) := by
    have two : F u ≤ 2 := a.visits s (mem_union_left _ um)
    by_cases adj : G.Adj u z
    · by_cases early : Earlier G (B ∪ C) y ℓ u
      · simp only [P,if_pos adj,if_pos (And.intro early adj)]
        omega
      have one : F u ≤ 1 := a.one_late s um early
      rw [if_pos adj]
      omega
    · rw [if_neg adj]
      omega
  have sum := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,← card_filter,← card_filter] at sum
  have rare : (B.filter P).card ≤ t := by
    simpa only [hits,before,filter_filter,P] using few
  rw [path_sum]
  change (∑ u ∈ B, F u) + (B.filter fun u => G.Adj u z).card ≤ 2*B.card + t
  rw [mul_comm 2]
  exact sum.trans (Nat.add_le_add_left rare _)

end Erdos917.Profile
