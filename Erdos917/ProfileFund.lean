import Erdos917.ProfileContact

/-!
# A two-sided payment inequality on certified graph edges
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph ColumnElim

variable {V : Type*} {G : SimpleGraph V} {A B C O : Finset V}
  {r μ k h l α β σ H H₁ K D : ℕ} {a : A} {b : B}
  {M : B → Finset A} {u : B → ℕ} {v w : B → A → ℕ} {p : A → ℕ}

/-- Use a single row bound and the total contact payments in each part.
All private-set parameters are supplied by the induced matching bound. -/
theorem fund_bound (crit : EdgeCritical G 5) (low : MatchingBound G μ)
    (cert : ∀ y, ∀ x ∈ M y, Priced G A B O r y x)
    (lim : ∀ x, p x ≤ H) (maxw : ∀ y x, w y x ≤ H₁)
    (cap : ∀ y x, (v y x)^2 ≤ K)
    (row : ∀ x, p x * missedWeight (adjCols G A B) u x ≤ D)
    (paid : ∀ y, ∀ x ∈ M y, (v y x)^2 ≤ σ * request G B β r x.val)
    (hh : 1 ≤ h) (hl : 1 ≤ l) (k : ℕ)
    (slope : ∀ y, ∀ x ∈ M y, w y x + (u y)^2 + (v y x)^2*(l+1) ≤ 2*u y*v y x*l) (α : ℕ) :
    (h-1) * ((k-1) * (∑ y, ∑ x ∈ M y, request G A α r y.val * (p x * w y x))) ≤
      α*((h-1) * (H*(B.card*((k-1)*(2*k*(30*μ))*H₁)))) +
      k * ((h-1) * l * (fund G A O α * D) +
        α*(tollRow l h (30*μ) K (σ * fund G B O β) * (∑ x, p x))) := by
  have t := two_prices (N := adjCols G A B) (M := M) (a := fun y _ => request G A α r y.val)
    (d := fun i : O => contact G A α i.val) (z := fun j : O => σ * contact G B β j.val)
    (D := fun _ : O => D) lim maxw cap (fun _ x _ => row x)
    (fun y x hx => (cert y x hx).charges α β σ (paid y x hx))
    (adj_private crit low A O) (adj_private crit low B O) hh hl k slope α
  have pay (y : B) : min α (request G A α r y.val) = request G A α r y.val :=
    min_eq_right (request_le G A α r y.val)
  have right : (∑ j : O, σ * contact G B β j.val) = σ * fund G B O β := by
    rw [fund,Finset.mul_sum]
  simpa only [pay,Fintype.card_coe,fund_clip,right] using t

/-- The same two witnesses are valid after reversing the rectangle. -/
theorem Priced.reverse (c : Priced G A B O r b a) : Priced G B A O r a b := by
  obtain ⟨i,j,L,Z,di,dj,cut⟩ := c
  refine ⟨j,i,fun y => ¬Z y,fun x => ¬L x,dj,di,cut.right,cut.left,
    near_iff.mpr (near_iff.mp cut.edge).symm,cut.no,not_not.mpr cut.yes,?_⟩
  intro y hy x hx h ne
  exact not_congr (cut.agree x hx y hy (near_iff.mpr (near_iff.mp h).symm) ne.symm).symm

end Erdos917.Profile
