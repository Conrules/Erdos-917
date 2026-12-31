import Erdos917.ProfileBill
import Erdos917.ProfileFloor

/-!
# A lower bound on the total normalized deficit in a shore
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

variable {Y : Type*} [Fintype Y] {ω u : Y → ℝ} {seen : Y → Prop}
  {q β w : ℝ} {f : Frame} {D : ℕ} {P : List Mix}
  {x : ℝ}

theorem value_floor (p : Fits q β w ω u seen) (ok : f.ok D P)
    (skip : ∀ y, ¬seen y → (D:ℝ) ≤ scale*u y) (y : Y) :
    (D:ℝ)*ω y ≤ scale*(ω y*u y) +
      ω y * tested seen (fun i => total f.d f.k (P.map (Mix.ray f)) (u i)) y := by
  have test := (Bool.and_eq_true _ _).mp ok
  have baseBound : (D:ℝ) ≤ scale*u y +
      tested seen (fun i => total f.d f.k (P.map (Mix.ray f)) (u i)) y := by
    by_cases v : seen y
    · rw [tested, if_pos v]
      exact verify_sound scale_pos test.2 (p.inputs y)
    · simpa [tested,v] using skip y v
  refine (mul_le_mul_of_nonneg_right baseBound (p.nonneg y)).trans (le_of_eq ?_)
  ring

/-- A sheet consists of the target intercept D and a combination P.
The bill accounts for both families of tests. -/
theorem sheet_bound (p : Fits q β w ω u seen) (h : Inside f q β w) (ok : f.ok D P)
    (skip : ∀ y, ¬seen y → (D:ℝ) ≤ scale*u y) :
    (D:ℝ)*toMass f.s ≤ scale*(∑ y, ω y*u y) + f.bill P := by
  have good := (Bool.and_eq_true _ _).mp ok
  have pay := bill_sum p h P (fun m hm => of_decide_eq_true (List.all_eq_true.mp good.1 m hm))
  have k := sum_le_sum (s := univ) fun y _ => value_floor p ok skip y
  rw [← Finset.mul_sum,p.size,sum_add_distrib,← Finset.mul_sum] at k
  exact (mul_le_mul_of_nonneg_left h.smin (Nat.cast_nonneg D)).trans
    (k.trans (add_le_add_right pay _))

end Erdos917.Profile
