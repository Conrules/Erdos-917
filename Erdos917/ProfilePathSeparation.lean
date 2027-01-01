import Erdos917.ProfilePathShort
import Erdos917.ProfilePathCount
import Erdos917.ProfilePathDegrees

/-!
# A near-complete neighborhood in the largest part separates contacts
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L T : Finset V} {u v x y z p b : V}
  {r k d i j ℓ : ℕ} {q β : ℝ} {w : ℕ → V} {f : V → Fin 5}

theorem ShorePath.row_sum (a : ShorePath G B C y z ℓ w)
    (s : Probe G A B C O R q β r d) (ok : WideReady G A (B ∪ C) R r k)
    (pr : p ∈ R) (yp : G.Adj y p) (zp : G.Adj z p)
    (cap : ℓ+2 ≤ k) :
    (∑ i ∈ range (ℓ+1), ((hits G A (w i)).card:ℝ)) + 2*(hits G A p).card ≤
      ((ℓ:ℝ)+1)*(A.card+(r:ℝ)) := by
  have odd := a.odd s.parts
  have up := sum_le_sum (s := range (ℓ+1)) fun _ hi =>
    a.few_rows s ok pr yp zp cap (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [sum_const,card_range,smul_eq_mul] at up
  have h := charge_total (show 1 ≤ ℓ by omega) G A w p
  have le : (∑ i ∈ range (ℓ+1), (hits G A (w i)).card) + 2*(hits G A p).card ≤
      (ℓ+1)*(A.card+r) := by
    rw [Nat.mul_add]
    omega
  exact_mod_cast le

/-- If both ends of an odd path are neighbors, the row count and the
two-visit inequality give a length-sensitive upper bound. -/
theorem ShorePath.length_cost (a : ShorePath G B C y z ℓ w)
    (s : Probe G A B C O R q β r d) (ok : WideReady G A (B ∪ C) R r k)
    (pr : p ∈ R) (yp : G.Adj y p) (zp : G.Adj z p) (cap : ℓ+2 ≤ k) :
    2*((hits G A p).card:ℝ) + ((ℓ:ℝ)-3)*(A.card*q) < 2*A.card := by
  linarith only [a.row_sum s ok pr yp zp cap,a.degree_sum s.parts,s.parts.total_T]

/-- Two single contacts suffice. No lower density assumption is made
on either of p's neighborhoods in B and C. -/
theorem Probe.separate_contacts (s : Probe G A B C O R q β r d)
    (ok : WideReady G A (B ∪ C) R r k)
    (budget : 2*((B ∪ C).card:ℝ) ≤ k*(A.card*q))
    (pr : p ∈ R) (high : A.card*(1-q) ≤ ((hits G A p).card:ℝ))
    (ym : y ∈ hits G B p) (zm : z ∈ hits G C p) :
    ¬ Joined G (B ∪ C) y z := by
  intro joined
  obtain ⟨ℓ,w,a⟩ := joined.shortest (hits_sub ym) (hits_sub zm)
  have cap := a.test_size s.parts budget
  have yp := (hits_iff.mp ym).2
  have zp := (hits_iff.mp zm).2
  have odd := a.odd s.parts
  by_cases short : ℓ ≤ 3
  · exact (a.short_sum s pr yp zp high short).not_ge (a.row_sum s ok pr yp zp cap)
  have long : (5:ℝ) ≤ ℓ := by exact_mod_cast (show 5 ≤ ℓ by omega)
  have cost := mul_le_mul_of_nonneg_right long (mul_pos s.parts.pos s.parts.q0).le
  linarith only [a.length_cost s ok pr yp zp cap,high,cost]

end Erdos917.Profile
