import Erdos917.RouteSum
import Erdos917.RouteDisjoint

/-!
# The two-star estimate for arbitrary finite probability distributions
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*}
  {N : Y → Finset X} {Q : J → Finset Y} {U : Finset X}
  {a : X → ℝ} {t r : ℕ} {k : ℕ}
  {P : I → Finset X} {M : Y → Finset X} {m : ℕ}
  {W : I → Bool → Spokes X t}
  [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  {α : I → X → ℝ}

omit [Fintype X] in
theorem pair_fee (N : Y → Finset X) (Q : J → Finset Y)
    (W : I → Bool → Spokes X t) (k : ℕ) :
    (k:ℝ)*(∑ y, ((omitAt N W y).card:ℝ)) +
      2*(∑ j, ((failed N Q (hubs W) (leaves W) j).card:ℝ)) =
      ∑ i, ((k:ℝ)*(skipCols N (W i true) (W i false)).card +
        2*(starLoss N Q (W i true) + starLoss N Q (W i false))) := by
  rw [← Nat.cast_sum,skip_sum,Nat.cast_sum,failures_sum,
    mul_sum,mul_sum,← sum_add_distrib]

theorem pick_pair (N : Y → Finset X) (Q : J → Finset Y)
    (laws : ∀ i, Law (P i) (α i)) (k t : ℕ) :
    ∃ W : I → Bool → Spokes X t, (∀ i b, (W i b).inPart (P i)) ∧
      (k:ℝ)*(∑ y, ((omitAt N W y).card:ℝ)) +
        2*(∑ j, ((failed N Q (hubs W) (leaves W) j).card:ℝ)) ≤
      ∑ i, sampleCharge N Q (α i) k t := by
  choose W hW using (fun i => (laws i).local_price N Q (Nat.cast_nonneg k) t)
  refine ⟨W,fun i => (hW i).1,?_⟩
  rw [pair_fee]
  exact sum_le_sum fun i _ => (hW i).2

theorem pair_count (ht : 1 ≤ t) (inside : ∀ i b, (W i b).inPart (P i))
    (cert : ∀ y, ∀ x ∈ M y, ∃ i j L R, Cut N (P i) (Q j) y x L R)
    (p : PrivateBound (fun j => (Q j : Set Y)) m) (k : ℕ) :
    k * (∑ y, (M y).card) ≤
      k * ((k+1) * (∑ y, (omitAt N W y).card) + Fintype.card X * m) +
      2 * ((k+1) * (∑ j, (failed N Q (hubs W) (leaves W) j).card) +
        Fintype.card J * Fintype.card X) := by
  obtain ⟨pick,plan⟩ := plan_pair ht N inside
  refine route_count (P := P) (N := N) (u := pointTo pick) ?_ p k
  intro y x hx
  obtain ⟨i,j,L,R,c⟩ := cert y x hx
  exact ⟨i,j,L,R,c,c.routes plan (missed_links N Q (hubs W) (leaves W))⟩

/-- Only an average over two rows and the lower tail of the mass
of the column neighborhoods occur in the price of each law. -/
theorem two_stars (laws : ∀ i, Law (P i) (α i))
    (cert : ∀ y, ∀ x ∈ M y, ∃ i j L R, Cut N (P i) (Q j) y x L R)
    (p : PrivateBound (fun j => (Q j : Set Y)) m) (k : ℕ) (ht : 1 ≤ t) :
    (k:ℝ) * (∑ y, ((M y).card:ℝ)) ≤
      ((k:ℝ)+1) * (∑ i, sampleCharge N Q (α i) k t) +
      k*((Fintype.card X:ℝ)*m) + 2*(Fintype.card J:ℝ)*Fintype.card X := by
  obtain ⟨W,inside,h⟩ := pick_pair N Q laws k t
  have cnt := Nat.cast_le (α := ℝ) |>.mpr (pair_count ht inside cert p k)
  push_cast at cnt
  linarith only [cnt,mul_le_mul_of_nonneg_left h (show 0 ≤ (k:ℝ)+1 by positivity)]


end Erdos917.ColumnElim
