import Erdos917.ProfileColumnBridge

/-!
# Charging a witness once for the largest request it can face
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph ColumnElim

variable {V : Type*} {G : SimpleGraph V} {A B O U W : Finset V}
  {r s μ k h l α β σ H H₁ K D : ℕ} {a : U} {b : W}
  {M : W → Finset U} {u : W → ℕ} {v w : W → U → ℕ} {p : U → ℕ}
  {D' : V → Finset V}

noncomputable def columnCharge (G : SimpleGraph V) (D' : V → Finset V)
    (W : Finset V) (β : ℕ) (j : V) :=
  (hits G W j).sup fun y => contact G (D' y) β j

noncomputable def columnFund (G : SimpleGraph V) (D' : V → Finset V)
    (W O : Finset V) (β : ℕ) :=
  ∑ j : O, columnCharge G D' W β j.val

theorem columnCharge_le {j : V} {n : ℕ}
    (h : ∀ y ∈ hits G W j, contact G (D' y) β j ≤ n) :
    columnCharge G D' W β j ≤ n := Finset.sup_le h

theorem columnCharge_cap (G : SimpleGraph V) (D' : V → Finset V) (W : Finset V)
    (β : ℕ) (j : V) : columnCharge G D' W β j ≤ β :=
  columnCharge_le (fun _ _ => contact_le _ _ _ _)

theorem Subrect.column_charges (c : Subrect G A (D' b.val) U W O r s b a)
    (first : U ⊆ A) (second : b.val ∈ D' b.val) (α β σ : ℕ)
    (paid : (v b a)^2 ≤ σ * request G (D' b.val) β s a.val) :
    ∃ i j : O, ∃ L Z,
      request G A α r b.val ≤ selected G A U α i.val ∧
      (v b a)^2 ≤ σ * columnCharge G D' W β j.val ∧
      Cut (adjCols G U W) (adjCols G U O i) (adjCols G W O j) b a L Z := by
  obtain ⟨i,j,L,Z,di,dj,cut⟩ := c
  have fi : (⟨a.val,first a.property⟩ : A) ∈ near G A i.val :=
    near_iff.mpr ((near_iff (A := U) (u := a)).mp cut.left)
  have fj : (⟨b.val,second⟩ : D' b.val) ∈ near G (D' b.val) j.val :=
    near_iff.mpr ((near_iff (A := W) (u := b)).mp cut.right)
  have mi : (hits G U i.val).Nonempty :=
    ⟨a.val,hits_iff.mpr ⟨a.property,near_iff.mp cut.left⟩⟩
  have mj : b.val ∈ hits G W j.val := hits_iff.mpr ⟨b.property,near_iff.mp cut.right⟩
  refine ⟨i,j,L,Z,?_,?_,cut⟩
  · rw [selected,if_pos mi]
    exact request_paid α di fi
  exact paid.trans (Nat.mul_le_mul_left σ ((request_paid β dj fj).trans
    (Finset.le_sup (f := fun y => contact G (D' y) β j.val) mj)))

theorem column_bound {s : W → U → ℕ} (first : U ⊆ A) (second : ∀ y ∈ W, y ∈ D' y)
    (crit : EdgeCritical G 5) (low : MatchingBound G μ)
    (cert : ∀ y, ∀ x ∈ M y, Subrect G A (D' y.val) U W O r (s y x) y x)
    (lim : ∀ x, p x ≤ H) (maxw : ∀ y x, w y x ≤ H₁)
    (cap : ∀ y x, (v y x)^2 ≤ K)
    (row : ∀ x, p x * missedWeight (adjCols G U W) u x ≤ D)
    (paid : ∀ y, ∀ x ∈ M y, (v y x)^2 ≤ σ * request G (D' y.val) β (s y x) x.val)
    (hh : 1 ≤ h) (hl : 1 ≤ l) (k : ℕ)
    (slope : ∀ y, ∀ x ∈ M y, w y x + (u y)^2 + (v y x)^2*(l+1) ≤ 2*u y*v y x*l) (α : ℕ) :
    (h-1) * ((k-1) * (∑ y, ∑ x ∈ M y, request G A α r y.val * (p x * w y x))) ≤
      α*((h-1) * (H*(W.card*((k-1)*(2*k*(30*μ))*H₁)))) +
      k * ((h-1) * l * (selectedFund G A U O α * D) +
        α*(tollRow l h (30*μ) K (σ * columnFund G D' W O β) * (∑ x, p x))) := by
  have t := two_prices (N := adjCols G U W) (M := M) (a := fun y _ => request G A α r y.val)
    (d := fun i : O => selected G A U α i.val) (z := fun j : O => σ * columnCharge G D' W β j.val)
    (D := fun _ : O => D) lim maxw cap (fun _ x _ => row x)
    (fun y x hx => (cert y x hx).column_charges first (second _ y.property) α β σ (paid y x hx))
    (adj_private crit low U O) (adj_private crit low W O) hh hl k slope α
  have pay (y : W) : min α (request G A α r y.val) = request G A α r y.val :=
    min_eq_right (request_le G A α r y.val)
  have right : (∑ j : O, σ * columnCharge G D' W β j.val) = σ * columnFund G D' W O β := by
    rw [columnFund,Finset.mul_sum]
  simpa only [pay,Fintype.card_coe,selected_product,right] using t

end Erdos917.Profile
