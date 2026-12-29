import Erdos917.ReuseMoment

/-!
# Edges with at least one frequently usable witness
-/

namespace Erdos917.Reuse
open SimpleGraph Finset
open scoped Classical

open Draw Avoiding TraceFit EdgeRows Rooted

variable {V I : Type*} {G : SimpleGraph V} {X Y : Finset V}
  {P : V → V → Prop} {m k t : ℕ} {D : ℝ}


def Frequent (G : SimpleGraph V) (X Y : Finset V) (P : V → V → Prop)
    (D : ℝ) (x y : V) : Prop :=
  ∃ p, ¬ P p x ∧ y ∈ columns G X Y x p ∧ D ≤ (columns G X Y x p).card

variable [Fintype V]

/-- This counts the union of all high multiplicity stars on the residual side. -/
theorem frequent (left : Residual G X P m) (right : TraceBound G Y k) (pos : 0 < D) (t : ℕ) :
    Avoiding.count X Y (Frequent G X Y P D) * D^t ≤
      m*(Y.card:ℝ)^(t+1) + (X.card:ℝ)^2*(k:ℝ)^(t+1) := by
  let w (x y : V) := if Frequent G X Y P D x y then D else 0
  have ok : Admissible G X Y P w := by
    intro x _ y _ h
    by_cases yes : Frequent G X Y P D x y
    · rw [show w x y = D by simp [w,yes]]
      exact yes
    simp [w,yes] at h
  apply le_trans _ (weighted left right ok t)
  unfold Avoiding.count
  simp only [sum_mul]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases yes : Frequent G X Y P D x y <;> simp [w,yes,pos]

/-- Use the ambient order for a bound independent of both shore sizes. -/
theorem frequent_global (left : Residual G X P m) (right : TraceBound G Y k)
    (pos : 0 < D) (t : ℕ) :
    Avoiding.count X Y (Frequent G X Y P D) * D^t ≤
      m*(Fintype.card V:ℝ)^(t+1) + (Fintype.card V:ℝ)^2*(k:ℝ)^(t+1) := by
  apply (frequent left right pos t).trans
  have hx : (X.card:ℝ) ≤ Fintype.card V := Nat.cast_le.mpr (card_le_univ _)
  have hy : (Y.card:ℝ) ≤ Fintype.card V := Nat.cast_le.mpr (card_le_univ _)
  gcongr

end Erdos917.Reuse
