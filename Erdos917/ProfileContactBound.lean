import Erdos917.ProfileContactFund
import Erdos917.ProfileContactRequest

/-!
# A price test for the discounted deletion entries
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph ColumnElim

variable {V : Type*} {G : SimpleGraph V} {A O U W D R : Finset V}
  {r s μ k h l α β σ H H₁ K N : ℕ} {a : A} {b : W}
  {M : W → Finset A} {u : W → ℕ} {v w : W → A → ℕ} {p : A → ℕ}
  {Z : V → Finset V} {F : V → V → V → Fin 5}

theorem Subrect.plan_charges
    (c : Subrect G A (D \ leaveOut G A U R Z (a.val,b.val)) A W O r
      (r+(reversedSet G F (U \ leaveOut G A U R Z (a.val,b.val)) (a.val,b.val)).card) b a)
    (plan : ContactPlan G A U R Z) (cols : W ⊆ D \ U) (α β σ : ℕ)
    (paid : (v b a)^2 ≤ σ * planRequest G F A D U R Z β r (a.val,b.val)) :
    ∃ i j : O, ∃ L Q,
      request G A α r b.val ≤ selected G A A α i.val ∧
      (v b a)^2 ≤ σ * planCharge G A D U W R β j.val ∧
      Cut (adjCols G A W) (adjCols G A O i) (adjCols G W O j) b a L Q := by
  obtain ⟨i,j,L,Q,di,dj,cut⟩ := c
  let e := (a.val,b.val)
  have cl : b.val ∈ D \ leaveOut G A U R Z e :=
    sdiff_subset_sdiff (Subset.refl D) (leaveOut_sub e) (cols b.property)
  have fj : (⟨b.val,cl⟩ : ↥(D \ leaveOut G A U R Z e)) ∈ near G (D \ leaveOut G A U R Z e) j.val :=
    near_iff.mpr ((near_iff (A := W) (u := b)).mp cut.right)
  have mi : (hits G A i.val).Nonempty :=
    ⟨a.val,hits_iff.mpr ⟨a.property,near_iff.mp cut.left⟩⟩
  have mj : e.2 ∈ hits G W j.val := hits_iff.mpr ⟨b.property,near_iff.mp cut.right⟩
  refine ⟨i,j,L,Q,?_,?_,cut⟩
  · rw [selected,if_pos mi]
    exact request_paid α di cut.left
  exact paid.trans (Nat.mul_le_mul_left σ
    ((request_paid (β-discount G A U R Z e) dj fj).trans (plan.pays e mj D β)))

theorem plan_bound (plan : ContactPlan G A U R Z) (cols : W ⊆ D \ U)
    (crit : EdgeCritical G 5) (low : MatchingBound G μ)
    (cert : ∀ y, ∀ x ∈ M y,
      Subrect G A (D \ leaveOut G A U R Z (x.val,y.val)) A W O r
        (r+(reversedSet G F (U \ leaveOut G A U R Z (x.val,y.val)) (x.val,y.val)).card) y x)
    (lim : ∀ x, p x ≤ H) (maxw : ∀ y x, w y x ≤ H₁)
    (cap : ∀ y x, (v y x)^2 ≤ K)
    (row : ∀ x, p x * missedWeight (adjCols G A W) u x ≤ N)
    (paid : ∀ y, ∀ x ∈ M y, (v y x)^2 ≤ σ * planRequest G F A D U R Z β r (x.val,y.val))
    (hh : 1 ≤ h) (hl : 1 ≤ l) (k : ℕ)
    (slope : ∀ y, ∀ x ∈ M y, w y x + (u y)^2 + (v y x)^2*(l+1) ≤ 2*u y*v y x*l) (α : ℕ) :
    (h-1) * ((k-1) * (∑ y, ∑ x ∈ M y, request G A α r y.val * (p x * w y x))) ≤
      α*((h-1) * (H*(W.card*((k-1)*(2*k*(30*μ))*H₁)))) +
      k * ((h-1) * l * (selectedFund G A A O α * N) +
        α*(tollRow l h (30*μ) K (σ * planFund G A D U W R O β) * (∑ x, p x))) := by
  have t := two_prices (N := adjCols G A W) (M := M) (a := fun y _ => request G A α r y.val)
    (d := fun i : O => selected G A A α i.val) (z := fun j : O => σ * planCharge G A D U W R β j.val)
    (D := fun _ : O => N) lim maxw cap (fun _ x _ => row x)
    (fun y x hx => (cert y x hx).plan_charges plan cols α β σ (paid y x hx))
    (adj_private crit low A O) (adj_private crit low W O) hh hl k slope α
  have pay (y : W) : min α (request G A α r y.val) = request G A α r y.val :=
    min_eq_right (request_le G A α r y.val)
  have right : (∑ j : O, σ * planCharge G A D U W R β j.val) = σ * planFund G A D U W R O β := by
    rw [planFund,Finset.mul_sum]
  simpa only [pay,Fintype.card_coe,selected_product,right] using t

end Erdos917.Profile
