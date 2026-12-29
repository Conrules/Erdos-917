import Erdos917.HalfCharge
import Erdos917.DegreeRemainder

/-!
# Quadratic bounds with optional allowance for negative matching prices

The factor h may equal one whenever w is nonnegative. A choice
independent of the sign is h = 1 + z.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

theorem arc_tangent {m B L J u d t r : ℝ}
    (hm : 0 ≤ m) (hB : 0 ≤ B) (hL : 0 ≤ L) (hu : 0 ≤ u)
    (cap : J ≤ m*B) (gain : 0 ≤ d → d*(J-u) ≤ B*L)
    (ht : 0 ≤ t) (hr : 0 ≤ r) :
    0 ≤ 4*r*(u+t*L-J)+(r*m+B-t*d)^2 := by
  have pay := surplus_tangent (J := J-u+m^2) (d := d) hm hB hL
    (by linarith only [cap,hu]) (fun hd => by rw [add_sub_cancel_right]; exact gain hd) ht hr
  linarith only [pay]

theorem negative_matching_price {m B D w d J z h : ℝ}
    (hm : 0 ≤ m) (hB : 0 ≤ B) (hD : 0 ≤ D) (hw : w ≤ 0)
    (hz : 0 ≤ z) (hh : 1+z ≤ h) (cap : J ≤ m*B) (raw : (w+d)*J ≤ B*D) :
    (d-z*w)*J ≤ B*(h*(D-m*w)) := by
  have lo := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hh
      (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hm hw).trans hD))) hB
  have inc := mul_le_mul_of_nonneg_left cap (mul_nonneg (by positivity : 0 ≤ 1+z) (neg_nonneg.mpr hw))
  linarith only [raw,inc,lo,mul_nonneg hB (mul_nonneg hz hD)]

variable {V : Type*} {G F : SimpleGraph V} {A I : Finset V} {f : V → V}
    {b : V → Fin 5} {a : V → ℝ} {w d B z u h r t : ℝ}

theorem PairWeights.shift_tangent (p : PairWeights G F A a w d)
    (s : CoverMatch G A I f) (le : F ≤ G) (col : BinaryOn G A b)
    (bound : ∀ x ∈ A \ I, 2*((A.filter (F.Adj x)).card : ℝ) ≤ B)
    (fit : 2*((A \ I).card : ℝ) ≤ B)
    (choice : z = 1 ∧ u = 0 ∨ z = 1/2 ∧ u = ((A \ I).card : ℝ)^2/2)
    (hh : 1 ≤ h) (allow : w < 0 → 1+z ≤ h) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    let m : ℝ := (A \ I).card
    let L := (∑ x ∈ A, a x)-m*w
    0 ≤ 4*r*(u+t*(h*L)-internalArcs F A)+(r*m+B-t*(d-z*w))^2 := by
  intro m L
  have hz : 0 ≤ z := by rcases choice with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> norm_num
  have hu : 0 ≤ u := by rcases choice with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> positivity
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hB : 0 ≤ B := (by positivity : 0 ≤ 2*((A \ I).card : ℝ)).trans fit
  have hL : 0 ≤ L := by
    unfold L m
    rw [← s.slack_sum a w]
    exact add_nonneg (sum_nonneg fun _ hx => p.paid s hx)
      (sum_nonneg fun _ hy => p.nonneg _ (s.stable.sub (mem_sdiff.mp hy).1))
  have cap := s.stable.incident_cap le bound
  have deg := s.all_degrees le bound fit
  refine arc_tangent hm hB (mul_nonneg (zero_le_one.trans hh) hL) hu cap ?_ ht hr
  intro hd
  rcases le_or_gt 0 w with hw | hw
  · exact (p.shifted_arcs s le col hw deg choice hd hB).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hL hh) hB)
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ hu) hd).trans
    (negative_matching_price hm hB (sum_nonneg p.nonneg) hw.le hz (allow hw) cap
      (all_arc_bound p.nonneg deg p.retained))

end Erdos917
