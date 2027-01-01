import Erdos917.ProfileContactBound
import Erdos917.ProfileThinRequest

/-!
# A common price for two kinds of columns
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph ColumnElim

variable {V : Type*} {G : SimpleGraph V} {A O U W D R I : Finset V}
  {r s μ k h l α β σ H H₁ K N : ℕ} {a : A} {b : W}
  {M : W → Finset A} {u : W → ℕ} {v w : W → A → ℕ} {p : A → ℕ}
  {Z : V → Finset V} {F : V → V → V → Fin 5}

def ThinCert (G : SimpleGraph V) (A D U W R O I : Finset V) (r : ℕ)
    (F : V → V → V → Fin 5) (Z : V → Finset V) (b : W) (a : A) : Prop :=
  if b.val ∈ I then
    Subrect G A (D \ leaveOut G A U R Z (a.val,b.val)) A W O r
      (r+(reversedSet G F (U \ leaveOut G A U R Z (a.val,b.val)) (a.val,b.val)).card) b a
  else Subrect G A D A W O r r b a

theorem contact_plan_le {x : V} (hit : (hits G W x).Nonempty) (β : ℕ) :
    contact G D β x ≤ planCharge G A D U W R β x := by
  have d := card_le_card (hits_mono (G := G) (v := x) (show D \ U ⊆ D from sdiff_subset))
  have e := card_le_card (show hits G A x ⊆ A from hits_sub)
  rw [planCharge,if_pos hit]
  split
  · rw [contact,near_hits]
    split <;> omega
  exact contact_le _ _ _ _

theorem ThinCert.charges (c : ThinCert G A D U W R O I r F Z b a)
    (plan : ContactPlan G A U R Z) (cols : W ⊆ D \ U) (α β σ : ℕ)
    (paid : (v b a)^2 ≤ σ * thinRequest G F A D U R I Z β r (a.val,b.val)) :
    ∃ i j : O, ∃ L Q,
      request G A α r b.val ≤ selected G A A α i.val ∧
      (v b a)^2 ≤ σ * planCharge G A D U W R β j.val ∧
      Cut (adjCols G A W) (adjCols G A O i) (adjCols G W O j) b a L Q := by
  unfold ThinCert at c
  by_cases hi : b.val ∈ I
  · rw [if_pos hi] at c
    simp only [thinRequest,if_pos hi] at paid
    exact c.plan_charges plan cols α β σ paid
  rw [if_neg hi] at c
  simp only [thinRequest,if_neg hi] at paid
  obtain ⟨i,j,L,Q,di,dj,cut⟩ := c
  have cl := sdiff_subset (cols b.property)
  have fj : (⟨b.val,cl⟩ : D) ∈ near G D j.val :=
    near_iff.mpr ((near_iff (A := W) (u := b)).mp cut.right)
  have mi : (hits G A i.val).Nonempty :=
    ⟨a.val,hits_iff.mpr ⟨a.property,near_iff.mp cut.left⟩⟩
  have mj : (hits G W j.val).Nonempty :=
    ⟨b.val,hits_iff.mpr ⟨b.property,near_iff.mp cut.right⟩⟩
  refine ⟨i,j,L,Q,?_,?_,cut⟩
  · rw [selected,if_pos mi]
    exact request_paid α di cut.left
  exact paid.trans (Nat.mul_le_mul_left σ ((request_paid β dj fj).trans (contact_plan_le mj β)))

end Erdos917.Profile
