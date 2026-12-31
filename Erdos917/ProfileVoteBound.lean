import Erdos917.ProfileVoteBridge
import Erdos917.ProfileSelectedBound

/-!
# A two-sided charge with a separate margin for each deletion
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph ColumnElim

variable {V : Type*} {G : SimpleGraph V} {A B O U W : Finset V}
  {r μ k h l α β σ H H₁ K D : ℕ} {a : U} {b : W}
  {M : W → Finset U} {u : W → ℕ} {v w : W → U → ℕ} {p : U → ℕ}

theorem variable_bound {s : W → U → ℕ} (first : U ⊆ A) (second : W ⊆ B)
    (crit : EdgeCritical G 5) (low : MatchingBound G μ)
    (cert : ∀ y, ∀ x ∈ M y, Subrect G A B U W O r (s y x) y x)
    (lim : ∀ x, p x ≤ H) (maxw : ∀ y x, w y x ≤ H₁)
    (cap : ∀ y x, (v y x)^2 ≤ K)
    (row : ∀ x, p x * missedWeight (adjCols G U W) u x ≤ D)
    (paid : ∀ y, ∀ x ∈ M y, (v y x)^2 ≤ σ * request G B β (s y x) x.val)
    (hh : 1 ≤ h) (hl : 1 ≤ l) (k : ℕ)
    (slope : ∀ y, ∀ x ∈ M y, w y x + (u y)^2 + (v y x)^2*(l+1) ≤ 2*u y*v y x*l) (α : ℕ) :
    (h-1) * ((k-1) * (∑ y, ∑ x ∈ M y, request G A α r y.val * (p x * w y x))) ≤
      α*((h-1) * (H*(W.card*((k-1)*(2*k*(30*μ))*H₁)))) +
      k * ((h-1) * l * (selectedFund G A U O α * D) +
        α*(tollRow l h (30*μ) K (σ * selectedFund G B W O β) * (∑ x, p x))) := by
  have t := two_prices (N := adjCols G U W) (M := M) (a := fun y _ => request G A α r y.val)
    (d := fun i : O => selected G A U α i.val) (z := fun j : O => σ * selected G B W β j.val)
    (D := fun _ : O => D) lim maxw cap (fun _ x _ => row x)
    (fun y x hx => (cert y x hx).local_charges first second α β σ (paid y x hx))
    (adj_private crit low U O) (adj_private crit low W O) hh hl k slope α
  have pay (y : W) : min α (request G A α r y.val) = request G A α r y.val :=
    min_eq_right (request_le G A α r y.val)
  have right : (∑ j : O, σ * selected G B W β j.val) = σ * selectedFund G B W O β := by
    rw [selectedFund,Finset.mul_sum]
  simpa only [pay,Fintype.card_coe,selected_product,right] using t

theorem positive_room {q : ℝ} {x : V}
    (high : 0 < request G B β (r+k) x) (cap : (β:ℝ) ≤ q+r) :
    (B.card:ℝ)+k ≤ q+(near G B x).card := by
  have c : B.card+(r+k) < β + (near G B x).card := by
    unfold request at high
    omega
  have c' := Nat.cast_lt (α := ℝ) |>.mpr c
  simp only [Nat.cast_add] at c'
  linarith only [c',cap]

end Erdos917.Profile
