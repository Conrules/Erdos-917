import Erdos917.RouteOmit

/-!
# Summing the failed links over the two choices of center
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*}
  {N : Y → Finset X} {Q : J → Finset Y} {U : Finset X}
  {a : X → ℝ} {t r : ℕ} {k : ℝ}
  {P : I → Finset X} {M : Y → Finset X} {m : ℕ}
  {W : I → Bool → Spokes X t}

variable [Fintype J]

/-- The number of right witnesses missing all common columns. -/
noncomputable def jointMiss (N : Y → Finset X) (Q : J → Finset Y) (x v : X) : ℝ :=
  ((univ.filter fun j => ¬∃ y ∈ Q j, x ∈ N y ∧ v ∈ N y).card : ℝ)

noncomputable def starLoss (N : Y → Finset X) (Q : J → Finset Y) (s : Spokes X t) :=
  ∑ z, jointMiss N Q s.center (s.ends z)

theorem jointMiss_pos (N : Y → Finset X) (Q : J → Finset Y) (x v : X) :
    0 ≤ jointMiss N Q x v := Nat.cast_nonneg _

theorem failures_sum [Fintype I] (N : Y → Finset X) (Q : J → Finset Y)
    (W : I → Bool → Spokes X t) :
    (∑ j, ((failed N Q (hubs W) (leaves W) j).card:ℝ)) =
      ∑ i, (starLoss N Q (W i true) + starLoss N Q (W i false)) := by
  simp only [failed,starLoss,jointMiss,card_filter,Nat.cast_sum,Fintype.sum_prod_type]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm,Fintype.sum_bool]
  rw [sum_comm (s := (univ : Finset J)),sum_comm (s := (univ : Finset J))]
  rfl

variable [Fintype Y]

/-- Expected cost of two stars with a charge for overlap. -/
noncomputable def sampleCharge (N : Y → Finset X) (Q : J → Finset Y) (a : X → ℝ)
    [Fintype X] (k : ℝ) (t : ℕ) :=
  2 * drawFee N a (jointMiss N Q) k t +
    (↑(t+1 : ℕ):ℝ)^2*(k*Fintype.card Y)*meanAt a a

theorem Law.local_price [Fintype X] (p : Law U a) (N : Y → Finset X)
    (Q : J → Finset Y) (hk : 0 ≤ k) (t : ℕ) :
    ∃ W : Bool → Spokes X t, (∀ b, (W b).inPart U) ∧
      k*(skipCols N (W true) (W false)).card +
        2*(starLoss N Q (W true) + starLoss N Q (W false)) ≤ sampleCharge N Q a k t := by
  obtain ⟨s,u,hs,hu,e⟩ := p.choose_pair N (jointMiss N Q) k (k*Fintype.card Y) t
  refine ⟨fun b => if b then s else u,?_,?_⟩
  · intro b
    cases b
    · exact hu
    · exact hs
  change k*(skipCols N s u).card + 2*(starLoss N Q s + starLoss N Q u) ≤ _
  refine le_trans ?_ e
  unfold Spokes.fee starLoss
  linarith only [missed_price hk N s u]


end Erdos917.ColumnElim
