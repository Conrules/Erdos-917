import Erdos917.ProfileSpineVisits

/-!
# Accounting for all potential last vertices on the path
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L T : Finset V} {u v x y z p b : V}
  {r k d i j ℓ t h n : ℕ} {q β : ℝ} {w : ℕ → V} {f : V → Fin 5}

theorem Terminal.early_small (e : Terminal G B C W y b ℓ r h)
    (narrow : W.card ≤ h*t) (ub : u ∈ B) (early : Earlier G (B ∪ C) y ℓ u) :
    (hits G W u).card ≤ t := by
  have lhs := e.small u ub early
  have rhs := (card_le_card (show hits G W b ⊆ W from hits_sub)).trans narrow
  exact (lt_of_mul_lt_mul_left (lhs.trans_le rhs) (Nat.zero_le h)).le

theorem Spine.early_sum (a : Spine G B C y b ℓ w) (e : Terminal G B C W y b ℓ r h)
    (s : Parts G A B C O q β r) (wc : W ⊆ C) (narrow : W.card ≤ h*t) :
    (∑ i ∈ range (ℓ+1), (hits G W (w i)).card) ≤ ℓ*t + W.card := by
  have each (i : ℕ) (im : i ∈ range ℓ) : (hits G W (w i)).card ≤ t := by
    rcases mem_union.mp (a.inside i) with ib|ic
    · exact e.early_small narrow ib (a.early i (mem_range.mp im))
    have empty : hits G W (w i) = ∅ := eq_empty_of_forall_notMem fun v vm =>
      s.right _ (wc (hits_sub vm)) _ ic (hits_iff.mp vm).2
    simp [empty]
  have sum := sum_le_sum each
  rw [sum_const,card_range,smul_eq_mul] at sum
  rw [sum_range_succ]
  exact Nat.add_le_add sum (card_le_card hits_sub)

theorem Spine.C_sum (a : Spine G B C y b ℓ w) (e : Terminal G B C W y b ℓ r h)
    (s : Parts G A B C O q β r) (wc : W ⊆ C) (narrow : W.card ≤ h*t) :
    (∑ i ∈ range (ℓ+1), (hits G C (w i)).card) + W.card ≤ 2*C.card + ℓ*t := by
  let F := fun u => ((range (ℓ+1)).filter fun i => G.Adj u (w i)).card
  have sw : (∑ u ∈ W, F u) ≤ ℓ*t + W.card := by
    rw [← path_sum]
    exact a.early_sum e s wc narrow
  have sc : (∑ u ∈ C \ W, F u) ≤ (C \ W).card*2 := by
    simpa only [sum_const,smul_eq_mul] using sum_le_sum (s := C \ W)
      (fun _ um => a.visits s (mem_union_right _ (mem_sdiff.mp um).1))
  rw [path_sum]
  have split := sum_sdiff (f := F) wc
  have sizes := card_sdiff_add_card_eq_card wc
  change (∑ u ∈ C, F u) + W.card ≤ 2*C.card + ℓ*t
  omega

end Erdos917.Profile
