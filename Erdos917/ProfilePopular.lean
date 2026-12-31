import Erdos917.ProfileBroad
import Erdos917.ProfileNoTriangle

/-!
# Two bounds at an endpoint of many three-edge paths
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d α μ : ℕ} {q θ β δ E τ η : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}

theorem Parts.every_link (s : Parts G A B C O q β r)
    (low : (C.card:ℝ) ≤ ((hits G C y).card:ℝ)+A.card*q) :
    ∀ b ∈ B, Linked G C r b y := by
  intro b ub
  apply linked_of_sum
  rw [near_hits,near_hits]
  have high : (C.card:ℝ)+r < ((hits G C b).card:ℝ)+(hits G C y).card := by
    linarith only [s.BC_degree ub,low]
  exact_mod_cast high

theorem Probe.first_cap (s : Probe G A B C O R q β r d) (pr : p ∈ R)
    (ym : y ∈ hits G B p) (zm : z ∈ hits G C p)
    (small : ((hits G A p ∩ hits G A y).card:ℝ) ≤ A.card*(1-β)) :
    ((hits G A p).card:ℝ) ≤ A.card*(1-q) := by
  have h := meet_size (B := A) (U := hits G A p) (W := hits G A y) hits_sub hits_sub
  rcases le_or_gt (C.card:ℝ) (((hits G C y).card:ℝ)+A.card*q) with low|high
  · have bound : ((hits G A p ∩ hits G A y).card:ℝ) ≤ r :=
      Nat.cast_le.mpr (s.linked_bound pr ym zm (s.parts.every_link low))
    linarith only [bound,h,s.parts.BA_degree (hits_sub ym),
      mul_le_mul_of_nonneg_left s.parts.far s.parts.pos.le]
  · linarith only [s.parts.deg_B (hits_sub ym),h,high,s.parts.other,small,
      Nat.cast_nonneg (α := ℝ) r]

theorem Probe.other_cap (s : Probe G A B C O R q β r d) (pr : p ∈ R)
    (ym : y ∈ hits G B p)
    (small : ((hits G A p ∩ hits G A y).card:ℝ) ≤ A.card*(1-β)) :
    ((hits G A p).card:ℝ)+(hits G C p).card ≤ (A.card:ℝ)+r := by
  rcases lt_or_ge (C.card:ℝ) (((hits G C y).card:ℝ)+(hits G C p).card) with high|low
  · linarith only [s.triangle_sum pr ym high,s.parts.other,
      mul_le_mul_of_nonneg_left s.parts.far s.parts.pos.le]
  · have h := meet_size (B := A) (U := hits G A p) (W := hits G A y) hits_sub hits_sub
    linarith only [s.parts.deg_B (hits_sub ym),h,low,s.parts.other,small,
      Nat.cast_nonneg (α := ℝ) r]

/-- Each of the last two bounds can use a path condition at just one
of the two contacts. -/
theorem Probe.caps (s : Probe G A B C O R q β r d) (pr : p ∈ R)
    (ym : y ∈ hits G B p) (zm : z ∈ hits G C p) (e : Numerous G B C r y z) :
    ((hits G A p).card:ℝ) ≤ A.card*(1-q) ∧
    ((hits G A p).card:ℝ)+(hits G C p).card ≤ (A.card:ℝ)+r ∧
    ((hits G A p).card:ℝ)+(hits G B p).card ≤ (A.card:ℝ)+r := by
  have small := s.swap.opposite pr zm ym e.swap
  have small' : ((hits G A p ∩ hits G A z).card:ℝ) ≤ A.card*(1-(1-β)) := by
    linarith only [s.opposite pr ym zm e]
  exact ⟨s.first_cap pr ym zm small,s.other_cap pr ym small,s.swap.other_cap pr zm small'⟩

theorem Probe.larger (s : Probe G A B C O R q β r d) (pr : p ∈ R)
    (am : a ∈ hits G A p) (ym : y ∈ hits G B p)
    (large : (A.card:ℝ)*β ≤ (hits G C p).card) :
    ((hits G B p).card:ℝ)+(hits G C p).card ≤ 2*(A.card:ℝ)*q ∧
    ((hits G A p).card:ℝ)+(hits G C p).card ≤ (C.card:ℝ)+r := by
  have above : (C.card:ℝ) < ((hits G C y).card:ℝ)+(hits G C p).card := by
    linarith only [s.parts.other,s.parts.BC_degree (hits_sub ym),large,
      Nat.cast_nonneg (α := ℝ) r]
  exact ⟨s.triangle_degree pr am ym above,s.triangle_sum pr ym above⟩

end Erdos917.Profile
