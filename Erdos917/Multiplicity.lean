import Erdos917.BridgeCount

/-!
# Averaging over representative choices

A single index selects one representative in each left row. A second,
independent index does the same on the right. Multiplicities on one
shore may be arbitrarily correlated. The identities below are over
natural numbers, with no divisions.
-/

namespace Erdos917
open Finset
open scoped Classical

variable {X Y I J : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

/-- The cost of a missing pair. -/
noncomputable def gap (H : X → Y → Prop) (x : X) (y : Y) : ℕ :=
  if ¬ H x y then 1 else 0

theorem missing_eq_sum (H : X → Y → Prop) :
    missing H = ∑ x, ∑ y, gap H x y := by
  unfold missing gap
  rw [← Fintype.sum_prod_type' (f := fun x y => if ¬ H x y then (1 : ℕ) else 0)]
  simp only [Fintype.card_subtype, sum_boole, Nat.cast_id]

variable {k : ℕ}

/-- How many times a point occurs in the entire array. -/
noncomputable def hits (a : Fin k → I → X) (x : X) : ℕ :=
  ∑ t, ∑ i, if a t i = x then 1 else 0

/-- Adjoin one copy of the original shore to a list of representatives. -/
def augment (a : I → X) : X ⊕ I → X := Sum.elim id a

theorem sum_augment (a : Fin k → I → X) (f : X → ℕ) :
    ∑ t, ∑ z : X ⊕ I, f (augment (a t) z) =
    ∑ x, (k + hits a x) * f x := by
  have delta (t : Fin k) (i : I) :
      f (a t i) = ∑ x, (if a t i = x then 1 else 0) * f x := by
    simp [ite_mul]
  have reps : ∑ t, ∑ i, f (a t i) = ∑ x, hits a x * f x := by
    simp only [hits, sum_mul]
    rw [sum_comm (s := univ) (t := univ) (f := fun x t =>
      ∑ i, (if a t i = x then 1 else 0) * f x)]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_comm (f := fun x i => (if a t i = x then 1 else 0) * f x)]
    exact sum_congr rfl fun i _ => delta t i
  simp only [Fintype.sum_sum_type, augment, Sum.elim_inl, Sum.elim_inr,
    id_eq, sum_add_distrib, add_mul, ← mul_sum]
  rw [reps]
  simp

/-- The three missing-pair counts of `bridgeCount` together with the
original missing pairs form one count on augmented shores. -/
theorem missing_augment (H : X → Y → Prop) (a : I → X) (b : J → Y) :
    missing (fun x y => H (augment a x) (augment b y)) =
    missing H + (missing (fun x j => H x (b j)) + (missing (fun i y => H (a i) y) +
      missing (fun i j => H (a i) (b j)))) := by
  simp only [missing_eq_sum, gap, Fintype.sum_sum_type, augment, Sum.elim_inl, Sum.elim_inr,
    id_eq, sum_add_distrib]
  ac_rfl

/-- Exact factorization of the sum over two independent sample indices. -/
theorem sum_missing_augment (H : X → Y → Prop) (a : Fin k → I → X) (b : Fin k → J → Y) :
    ∑ t, ∑ u, missing (fun x y => H (augment (a t) x) (augment (b u) y)) =
    ∑ x, ∑ y, (k + hits a x) * (k + hits b y) * gap H x y := by
  let f (x : X) := ∑ u, ∑ z, gap H x (augment (b u) z)
  calc
    _ = ∑ t, ∑ z, f (augment (a t) z) := by
      refine sum_congr rfl fun t _ => ?_
      rw [sum_comm (f := fun z u => ∑ w, gap H (augment (a t) z) (augment (b u) w))]
      exact sum_congr rfl fun u _ => missing_eq_sum _
    _ = _ := by
      rw [sum_augment]
      refine sum_congr rfl fun x _ => ?_
      unfold f
      rw [sum_augment, mul_sum]
      simp only [mul_assoc]

end Erdos917
