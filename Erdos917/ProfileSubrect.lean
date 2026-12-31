import Erdos917.ProfileFund

/-!
# Charging full degrees for bridges on smaller shores
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph ColumnElim

variable {V : Type*} {G : SimpleGraph V} {A B O U W : Finset V}
  {r s μ k h l α β σ H H₁ K D : ℕ} {a : U} {b : W}
  {M : W → Finset U} {u : W → ℕ} {v w : W → U → ℕ} {p : U → ℕ}

/-- The graph of marked entries uses U and W. The two witnesses
are charged for all neighbors in A and B, with different margins. -/
def Subrect (G : SimpleGraph V) (A B U W O : Finset V) (r s : ℕ) (b : W) (a : U) : Prop :=
  ∃ i j : O, ∃ L Z,
    (near G A i.val).card + (near G A b.val).card ≤ A.card+r ∧
    (near G B j.val).card + (near G B a.val).card ≤ B.card+s ∧
    Cut (adjCols G U W) (adjCols G U O i) (adjCols G W O j) b a L Z

theorem Subrect.charges (c : Subrect G A B U W O r s b a) (first : U ⊆ A)
    (second : W ⊆ B) (α β σ : ℕ)
    (paid : (v b a)^2 ≤ σ * request G B β s a.val) :
    ∃ i j : O, ∃ L Z,
      request G A α r b.val ≤ contact G A α i.val ∧
      (v b a)^2 ≤ σ * contact G B β j.val ∧
      Cut (adjCols G U W) (adjCols G U O i) (adjCols G W O j) b a L Z := by
  obtain ⟨i,j,L,Z,di,dj,cut⟩ := c
  have fi : (⟨a.val,first a.property⟩ : A) ∈ near G A i.val := near_iff.mpr ((near_iff (A := U) (u := a)).mp cut.left)
  have fj : (⟨b.val,second b.property⟩ : B) ∈ near G B j.val := near_iff.mpr ((near_iff (A := W) (u := b)).mp cut.right)
  exact ⟨i,j,L,Z,request_paid α di fi,
    paid.trans (Nat.mul_le_mul_left σ (request_paid β dj fj)),cut⟩

theorem Subrect.reverse (c : Subrect G A B U W O r s b a) : Subrect G B A W U O s r a b := by
  obtain ⟨i,j,L,Z,di,dj,cut⟩ := c
  refine ⟨j,i,fun y => ¬Z y,fun x => ¬L x,dj,di,cut.right,cut.left,
    near_iff.mpr (near_iff.mp cut.edge).symm,cut.no,not_not.mpr cut.yes,?_⟩
  intro y hy x hx h ne
  exact not_congr (cut.agree x hx y hy (near_iff.mpr (near_iff.mp h).symm) ne.symm).symm

theorem subrect_bound (first : U ⊆ A) (second : W ⊆ B)
    (crit : EdgeCritical G 5) (low : MatchingBound G μ)
    (cert : ∀ y, ∀ x ∈ M y, Subrect G A B U W O r s y x)
    (lim : ∀ x, p x ≤ H) (maxw : ∀ y x, w y x ≤ H₁)
    (cap : ∀ y x, (v y x)^2 ≤ K)
    (row : ∀ x, p x * missedWeight (adjCols G U W) u x ≤ D)
    (paid : ∀ y, ∀ x ∈ M y, (v y x)^2 ≤ σ * request G B β s x.val)
    (hh : 1 ≤ h) (hl : 1 ≤ l) (k : ℕ)
    (slope : ∀ y, ∀ x ∈ M y, w y x + (u y)^2 + (v y x)^2*(l+1) ≤ 2*u y*v y x*l) (α : ℕ) :
    (h-1) * ((k-1) * (∑ y, ∑ x ∈ M y, request G A α r y.val * (p x * w y x))) ≤
      α*((h-1) * (H*(W.card*((k-1)*(2*k*(30*μ))*H₁)))) +
      k * ((h-1) * l * (fund G A O α * D) +
        α*(tollRow l h (30*μ) K (σ * fund G B O β) * (∑ x, p x))) := by
  have t := two_prices (N := adjCols G U W) (M := M) (a := fun y _ => request G A α r y.val)
    (d := fun i : O => contact G A α i.val) (z := fun j : O => σ * contact G B β j.val)
    (D := fun _ : O => D) lim maxw cap (fun _ x _ => row x)
    (fun y x hx => (cert y x hx).charges first second α β σ (paid y x hx))
    (adj_private crit low U O) (adj_private crit low W O) hh hl k slope α
  have pay (y : W) : min α (request G A α r y.val) = request G A α r y.val :=
    min_eq_right (request_le G A α r y.val)
  have right : (∑ j : O, σ * contact G B β j.val) = σ * fund G B O β := by
    rw [fund,Finset.mul_sum]
  simpa only [pay,Fintype.card_coe,fund_clip,right] using t

end Erdos917.Profile
