import Erdos917.LocalIncidence

/-!
# Replacing the size of the independent set by a degree bound
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {A I : Finset V} {f : V → V}
    {b : V → Fin 5} {a : V → ℝ} {w d B t r : ℝ}

theorem MaxStable.incident_cap (s : MaxStable G A I) (le : F ≤ G)
    (bound : ∀ x ∈ A \ I, 2*((A.filter (F.Adj x)).card : ℝ) ≤ B) :
    internalArcs F A ≤ (A \ I).card * B := by
  rw [s.cover_sum le]
  have pay := sum_le_sum (s := A \ I) (g := fun _ => B) fun x hx => by
    have sub : ((I.filter (F.Adj x)).card : ℝ) ≤ (A.filter (F.Adj x)).card :=
      Nat.cast_le.mpr (card_le_card (filter_subset_filter _ s.sub))
    exact show ((A.filter (F.Adj x)).card : ℝ)+(I.filter (F.Adj x)).card ≤ B by
      linarith only [bound x hx,sub]
  rwa [sum_const,nsmul_eq_mul] at pay

theorem PairWeights.incident_bound (p : PairWeights G F A a w d) (s : CoverMatch G A I f)
    (le : F ≤ G) (col : BinaryOn G A b) (hd : 0 ≤ d)
    (bound : ∀ x ∈ A \ I, 2*((A.filter (F.Adj x)).card : ℝ) ≤ B)
    (floor : 2*((A \ I).card : ℝ) ≤ B) :
    d * (internalArcs F A - ((A \ I).card : ℝ)^2) ≤
      B * ((∑ x ∈ A, a x) - (A \ I).card * w) := by
  let C := A \ I
  let U := I \ C.image f
  have onC : 2*(∑ x ∈ C, pairSlack a f w x * ((I.filter (F.Adj x)).card : ℝ)) ≤
      B*(∑ x ∈ C, pairSlack a f w x) := by
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun x hx => ?_
    have sub : ((I.filter (F.Adj x)).card : ℝ) ≤ (A.filter (F.Adj x)).card :=
      Nat.cast_le.mpr (card_le_card (filter_subset_filter _ s.stable.sub))
    have lim : 2*((I.filter (F.Adj x)).card : ℝ) ≤ B :=
      le_trans (by linarith only [sub]) (bound x hx)
    linarith only [mul_le_mul_of_nonneg_right lim (p.paid s hx)]
  have onU := mul_le_mul_of_nonneg_right floor
    (show 0 ≤ ∑ y ∈ U, a y from sum_nonneg fun y hy =>
      p.nonneg y (s.stable.sub (mem_sdiff.mp hy).1))
  rw [← s.slack_sum a w,mul_add]
  exact (p.incident_sum s le col hd).trans (add_le_add onC onU)

theorem PairWeights.incident_tangent (p : PairWeights G F A a w d) (s : CoverMatch G A I f)
    (le : F ≤ G) (col : BinaryOn G A b)
    (bound : ∀ x ∈ A \ I, 2*((A.filter (F.Adj x)).card : ℝ) ≤ B)
    (floor : 2*((A \ I).card : ℝ) ≤ B) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    let m : ℝ := (A \ I).card
    0 ≤ 4*r*(m^2 + t*((∑ x ∈ A, a x)-m*w)-internalArcs F A)+(r*m+B-t*d)^2 := by
  have pos : 0 ≤ (∑ x ∈ A, a x) - (A \ I).card*w := by
    rw [← s.slack_sum a w]
    exact add_nonneg (sum_nonneg fun _ hx => p.paid s hx)
      (sum_nonneg fun _ hy => p.nonneg _ (s.stable.sub (mem_sdiff.mp hy).1))
  have cap := s.stable.incident_cap le bound
  exact surplus_tangent (Nat.cast_nonneg _) (le_trans (by positivity) floor) pos
    ((sub_le_self _ (sq_nonneg _)).trans cap)
    (fun hd => p.incident_bound s le col hd bound floor) ht hr

end Erdos917
