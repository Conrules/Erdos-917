import Erdos917.PairTangent

/-!
# Charging only the actual incidences of each matched vertex

A matched vertex may have many nonneighbors in the stable set.
Only its retained neighbors need a share of its surplus.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {A I : Finset V} {f : V → V}
    {b : V → Fin 5} {a : V → ℝ} {w d : ℝ} {x y : V}

theorem entry_nonnegative (F : SimpleGraph V) (x y : V) : 0 ≤ edgeEntry F x y := by
  unfold edgeEntry
  split <;> norm_num

theorem PairWeights.matched_local (p : PairWeights G F A a w d) (s : CoverMatch G A I f)
    (le : F ≤ G) (col : BinaryOn G A b) (hd : 0 ≤ d)
    (hx : x ∈ A \ I) (hy : y ∈ A \ I) :
    d*pairEntry F f x y ≤ d + pairSlack a f w x * edgeEntry F x (f y) +
      pairSlack a f w y * edgeEntry F y (f x) := by
  rcases s.pair_entry le col hx hy with one | ⟨_,xy,yx⟩
  · linarith only [mul_le_mul_of_nonneg_left one hd,
      mul_nonneg (p.paid s hx) (entry_nonnegative F x (f y)),
      mul_nonneg (p.paid s hy) (entry_nonnegative F y (f x))]
  rw [edgeEntry,edgeEntry,if_pos xy,if_pos yx]
  linarith only [p.internal s le col hd hx hy,p.paid s hx,p.paid s hy]

theorem PairWeights.unmatched_local (p : PairWeights G F A a w d) (s : CoverMatch G A I f)
    (hx : x ∈ A \ I) (hy : y ∈ I) :
    d*edgeEntry F x y ≤ pairSlack a f w x * edgeEntry F x y + a y := by
  have bound := p.outside s hx hy
  unfold edgeEntry at *
  split
  · next h => rw [if_pos h] at bound; simpa only [mul_one] using bound
  simp only [mul_zero,zero_add]
  exact p.nonneg _ (s.stable.sub hy)

theorem PairWeights.incident_sum (p : PairWeights G F A a w d) (s : CoverMatch G A I f)
    (le : F ≤ G) (col : BinaryOn G A b) (hd : 0 ≤ d) :
    let C := A \ I
    let U := I \ C.image f
    d * (internalArcs F A - (C.card : ℝ)^2) ≤
      2*(∑ x ∈ C, pairSlack a f w x * ((I.filter (F.Adj x)).card : ℝ)) +
      2*C.card*(∑ y ∈ U, a y) := by
  let C := A \ I
  let U := I \ C.image f
  let R := pairSlack a f w
  have inc : C.image f ⊆ I := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact s.mate _ hx
  have splitI (x : V) : (∑ y ∈ U, R x * edgeEntry F x y) +
      (∑ y ∈ C, R x * edgeEntry F x (f y)) =
      R x * ((I.filter (F.Adj x)).card : ℝ) := by
    rw [← edgeEntry_sum,← mul_sum,← mul_sum,← mul_add,← sum_image s.inj,sum_sdiff inc]
  have combine := sum_congr (s₁ := C) rfl fun x _ => splitI x
  rw [sum_add_distrib] at combine
  have flip : (∑ x ∈ C, ∑ y ∈ C, R y * edgeEntry F y (f x)) =
      ∑ x ∈ C, ∑ y ∈ C, R x * edgeEntry F x (f y) := sum_comm
  have left := sum_le_sum (s := C) fun _ hx =>
    sum_le_sum (s := C) fun _ hy => p.matched_local s le col hd hx hy
  have right := sum_le_sum (s := C) fun _ hx =>
    sum_le_sum (s := U) fun _ hy => p.unmatched_local s hx (mem_sdiff.mp hy).1
  simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at left right
  simp only [← mul_sum] at flip combine
  rw [s.pair_decomposition le]
  unfold R U C at *
  linarith only [left,right,flip,combine]

end Erdos917
