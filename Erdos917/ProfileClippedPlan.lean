import Erdos917.ProfileContactRequest
import Erdos917.ProfileGoodAverage

/-!
# Capping a contact discount by the remaining row allowance
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d α μ : ℕ} {q θ β δ E τ η : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}
  {Ω : ℝ} {κ ν : ℕ}
  {D H X₁ Y₁ : Finset V} {i j : Fin 5} {M m l t g : ℝ}
  {T : Finset (V × V)} {K : Finset V} {ω : V × V → ℝ} {ϕ : V → ℝ}
  {Z : V → Finset V} {L₀ : V → Prop}
  {J D₁ D₂ : Finset V} {d₀ : V → ℕ}

/-- A discount never has to cover more than the row can request, even
when the discount was chosen independently of the row. -/
noncomputable def clipped (G : SimpleGraph V) (A B U R : Finset V)
    (Z : V → Finset V) (q : ℝ) (e : V × V) : ℝ :=
  min (rowGap G A B e.1 q) (discount G A U R Z e : ℝ)

noncomputable def clipSum (G : SimpleGraph V) (A B U R : Finset V)
    (Z : V → Finset V) (q : ℝ) (w : V) : ℝ :=
  ∑ x ∈ A, clipped G A B U R Z q (x,w)

theorem Parts.clipped_nonneg (s : Parts G A B C O q θ r) (ax : x ∈ A) (w : V) :
    0 ≤ clipped G A B U R Z q (x,w) :=
  le_min (s.rowGap_pos ax).le (Nat.cast_nonneg _)

theorem Parts.clipSum_nonneg (s : Parts G A B C O q θ r) (w : V) :
    0 ≤ clipSum G A B U R Z q w :=
  sum_nonneg fun _ ax => s.clipped_nonneg ax w

theorem clipped_point (G : SimpleGraph V) (F : V → V → V → Fin 5)
    (A B U R : Finset V) (Z : V → Finset V) (ν r : ℕ) (e : V × V)
    (le : (ν:ℝ) ≤ A.card*q) :
    (ν:ℝ)-r ≤ (planRequest G F A B U R Z ν r e:ℝ) +
      ((B.card:ℝ)-(hits G B e.1).card) +
      (reversedSet G F (U \ leaveOut G A U R Z e) e).card +
      clipped G A B U R Z q e := by
  unfold clipped
  rw [add_min]
  refine le_min ?_ ((plan_point G F A B U R Z ν r e).trans
    (add_le_add_right (min_le_right _ _) _))
  unfold rowGap
  linarith only [le,Nat.cast_nonneg (α := ℝ) r,
    Nat.cast_nonneg (α := ℝ) (planRequest G F A B U R Z ν r e),
    Nat.cast_nonneg (α := ℝ) (reversedSet G F (U \ leaveOut G A U R Z e) e).card]

theorem ContactPlan.clipSum_eq (c : ContactPlan G A U R Z)
    (s : Parts G A B C O q θ r) (w : V) :
    clipSum G A B U R Z q w =
      ∑ x ∈ Z w, min (rowGap G A B x q) (surplus G A U R Z w : ℝ) := by
  have eq : (A.filter fun x => x ∈ Z w) = Z w := by
    ext x
    exact mem_filter.trans ⟨fun m => m.2,fun m => ⟨(c w).inside m,m⟩⟩
  rw [← eq,sum_filter]
  apply sum_congr rfl
  intro x ax
  simp only [clipped,discount]
  by_cases m : x ∈ Z w
  · simp [m]
  · rw [if_neg m,if_neg m,Nat.cast_zero,min_eq_right (s.rowGap_pos ax).le]

theorem ContactPlan.clipSum_bound (c : ContactPlan G A U R Z)
    (s : Parts G A B C O q θ r) (w : V) :
    clipSum G A B U R Z q w ≤ planCost U.card (A.card*q) ∧
    clipSum G A B U R Z q w ≤ (Z w).card*((U.card:ℝ)-(Z w).card) := by
  have bound : clipSum G A B U R Z q w ≤
      (Z w).card*min (A.card*q) (surplus G A U R Z w:ℝ) := by
    rw [c.clipSum_eq s]
    have each (x : V) (_ : x ∈ Z w) :
        min (rowGap G A B x q) (surplus G A U R Z w:ℝ) ≤
          min (A.card*q) (surplus G A U R Z w:ℝ) := by
      apply min_le_min_right
      unfold rowGap
      linarith only [hits_le G B x]
    have e := sum_le_sum each
    rwa [sum_const,nsmul_eq_mul] at e
  have cap : ((Z w).card:ℝ)+surplus G A U R Z w ≤ U.card := by exact_mod_cast c.cap w
  exact ⟨bound.trans (planCost_bound (Nat.cast_nonneg _) cap (mul_pos s.pos s.q0).le),
    bound.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (by linarith only [cap]))
      (Nat.cast_nonneg _))⟩

end Erdos917.Profile
