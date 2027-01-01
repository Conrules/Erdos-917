import Erdos917.ProfileScaledWitness

/-!
# Two simultaneous degree restrictions on a witness list
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph ColumnElim

variable {V : Type*} {G : SimpleGraph V} {A B O U W D R J : Finset V}
  {r s μ k h l α β σ H H₁ K N : ℕ} {a : A} {b : W}
  {M : W → Finset A} {u : W → ℕ} {v w : W → A → ℕ} {p : A → ℕ}
  {Z : V → Finset V} {F : V → V → V → Fin 5}
  {g ρ ξ t ε : ℝ}

/-- Test the degree into the accepted set before considering the total degree. -/
def CoversNarrow (G : SimpleGraph V) (A B U O W R J : Finset V) (c g ρ ξ : ℝ) : Prop :=
  ∀ j ∈ O, (hits G W j).Nonempty → ((hits G (B \ U) j).card:ℝ) ≤ c →
    (j ∈ R → (A.card:ℝ)+g ≤ (hits G A j).card + ((hits G B j).card:ℝ) + ρ →
      ((hits G B j).card:ℝ) ≤ g+ξ) → j ∈ J

theorem Subrect.narrow_witness
    (c : Subrect G A (B \ leaveOut G A U R Z (a.val,b.val)) A W O r
      (r+(reversedSet G F (U \ leaveOut G A U R Z (a.val,b.val)) (a.val,b.val)).card) b a)
    (plan : ScaledPlan G A U R Z t) (ht : 1 < t) (ub : U ⊆ B)
    (good : Useful G A U R F Z ε (a.val,b.val))
    (room : (B.card:ℝ)+ε ≤ g+(hits G B a.val).card)
    (gap : t*r+ρ ≤ (t-1)*ξ) (list : CoversNarrow G A B U O W R J (g+r) g ρ ξ) (α : ℕ) :
    ∃ i : O, ∃ j : J, ∃ L Q,
      request G A α r b.val ≤ selected G A A α i.val ∧
      Cut (adjCols G A W) (adjCols G A O i) (adjCols G W J j) b a L Q := by
  obtain ⟨i,j,L,Q,di,dj,cut⟩ := c
  have mi : (hits G A i.val).Nonempty :=
    ⟨a.val,hits_iff.mpr ⟨a.property,near_iff.mp cut.left⟩⟩
  have adj : G.Adj b.val j.val := near_iff.mp cut.right
  have mj : (hits G W j.val).Nonempty :=
    ⟨b.val,hits_iff.mpr ⟨b.property,adj⟩⟩
  have low := good.degree ub room dj
  have base : ((hits G (B \ U) j.val).card:ℝ) ≤ g+r := by
    refine le_trans ?_ low
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨b0,aj⟩ := hits_iff.mp hx
    obtain ⟨xb,xu⟩ := mem_sdiff.mp b0
    exact hits_iff.mpr ⟨mem_sdiff.mpr ⟨xb,fun h => xu (leaveOut_sub _ h)⟩,aj⟩
  have inJ : j.val ∈ J := by
    apply list _ j.property mj base
    intro jr high
    refine plan.full_degree good.1 jr adj.symm ht high ?_
    have tp : 0 ≤ t := by linarith only [ht]
    linarith only [mul_le_mul_of_nonneg_left low tp,gap]
  refine ⟨i,⟨j.val,inJ⟩,L,Q,?_,cut.left,cut.right,cut.edge,cut.yes,cut.no,cut.agree⟩
  rw [selected,if_pos mi]
  exact request_paid α di cut.left

end Erdos917.Profile
