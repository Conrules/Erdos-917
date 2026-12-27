import Erdos917.PairSumBound

/-!
# A quadratic consequence of the surplus bound

The two free prices need no relation to the gap d. In particular
the estimate is valid when the bound for retained edges gives
no improvement over the matching cost.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

theorem surplus_tangent {m J L d B t r : ℝ}
    (hm : 0 ≤ m) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (cap : J-m^2 ≤ m*B) (gain : 0 ≤ d → d*(J-m^2) ≤ B*L)
    (ht : 0 ≤ t) (hr : 0 ≤ r) :
    0 ≤ 4*r*(m^2+t*L-J)+(r*m+B-t*d)^2 := by
  have pay : J-m^2-t*L ≤ m*(B-t*d) ∨ J-m^2-t*L ≤ 0 := by
    by_cases pos : 0 < J-m^2
    · have bp := pos.trans_le cap
      have b : 0 < B := lt_of_not_ge fun h =>
        (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hm h)) bp
      have base : d*(J-m^2) ≤ B*L := by
        rcases le_total 0 d with hd|hd
        · exact gain hd
        exact (mul_nonpos_of_nonpos_of_nonneg hd pos.le).trans (mul_nonneg hB hL)
      rcases le_total B (t*d) with hi|lo
      · right
        apply nonpos_of_mul_nonpos_right _ b
        linarith only [mul_le_mul_of_nonneg_left base ht,mul_le_mul_of_nonneg_right hi pos.le]
      left
      apply le_of_mul_le_mul_left _ b
      linarith only [mul_le_mul_of_nonneg_left base ht,
        mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr lo)]
    exact Or.inr (sub_nonpos.mpr ((not_lt.mp pos).trans (mul_nonneg ht hL)))
  rcases pay with low|high
  · linarith only [mul_le_mul_of_nonneg_left low hr,sq_nonneg (r*m-B+t*d)]
  exact add_nonneg (mul_nonneg (by positivity) (by linarith only [high])) (sq_nonneg _)

variable {V : Type*} {G F : SimpleGraph V} {A I : Finset V} {f : V → V}
    {b : V → Fin 5} {a : V → ℝ} {w d : ℝ}

theorem PairWeights.tangent (p : PairWeights G F A a w d) (s : CoverMatch G A I f)
    (le : F ≤ G) (col : BinaryOn G A b) {B t r : ℝ}
    (one : 2*(I.card : ℝ) - (A \ I).card ≤ B) (two : 2*((A \ I).card : ℝ) ≤ B)
    (ht : 0 ≤ t) (hr : 0 ≤ r) :
    let m : ℝ := (A \ I).card
    0 ≤ 4*r*(m^2 + t*((∑ x ∈ A, a x)-m*w)-internalArcs F A)+(r*m+B-t*d)^2 := by
  have pos : 0 ≤ (∑ x ∈ A, a x) - (A \ I).card*w := by
    rw [← s.slack_sum a w]
    exact add_nonneg (sum_nonneg fun _ hx => p.paid s hx)
      (sum_nonneg fun _ hy => p.nonneg _ (s.stable.sub (mem_sdiff.mp hy).1))
  have size : 0 ≤ B := le_trans (by positivity) two
  have mul := mul_le_mul_of_nonneg_left one (Nat.cast_nonneg (α := ℝ) (A \ I).card)
  have cap : internalArcs F A - ((A \ I).card : ℝ)^2 ≤ (A \ I).card * B := by
    linarith only [s.arc_cap le col,mul]
  exact surplus_tangent (Nat.cast_nonneg _) size pos cap
    (fun hd => p.arc_surplus s le col hd one two) ht hr

end Erdos917
