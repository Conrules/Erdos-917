import Erdos917.PairSurplus

/-!
# Summing both kinds of extra charges

Write m for the matching size and i for the stable set size.
One unit of surplus on a matched pair is used at most 2i-m
times. A unit at an unmatched point is used at most 2m times.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {A I : Finset V} {f : V → V}
    {b : V → Fin 5} {a : V → ℝ} {w d : ℝ}

theorem PairWeights.matched_sum (p : PairWeights G F A a w d) (s : CoverMatch G A I f)
    (le : F ≤ G) (col : BinaryOn G A b) (hd : 0 ≤ d) :
    let C := A \ I
    d * (∑ x ∈ C, ∑ y ∈ C, pairEntry F f x y) ≤
      d*C.card*C.card + C.card * ∑ x ∈ C, pairSlack a f w x := by
  let C := A \ I
  have e := sum_le_sum (s := C) fun _ hx =>
    sum_le_sum (s := C) fun _ hy => p.internal s le col hd hx hy
  simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at e
  dsimp only
  unfold C at e
  linarith only [e]

theorem PairWeights.unmatched_sum (p : PairWeights G F A a w d) (s : CoverMatch G A I f) :
    let C := A \ I
    let U := I \ C.image f
    d * (∑ x ∈ C, ∑ y ∈ U, edgeEntry F x y) ≤
      U.card * (∑ x ∈ C, pairSlack a f w x) + C.card * ∑ z ∈ U, a z := by
  let C := A \ I
  let U := I \ C.image f
  have e := sum_le_sum (s := C) fun _ hx =>
    sum_le_sum (s := U) fun _ hy => p.outside s hx (mem_sdiff.mp hy).1
  simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at e
  exact e

theorem CoverMatch.unmatched_card (s : CoverMatch G A I f) :
    ((I \ (A \ I).image f).card : ℝ) + (A \ I).card = I.card := by
  have inc : (A \ I).image f ⊆ I := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact s.mate _ hx
  have len := card_sdiff_add_card_eq_card inc
  rw [card_image_iff.mpr s.inj] at len
  exact_mod_cast len

theorem PairWeights.arc_surplus (p : PairWeights G F A a w d) (s : CoverMatch G A I f)
    (le : F ≤ G) (col : BinaryOn G A b) (hd : 0 ≤ d) {B : ℝ}
    (one : 2*(I.card : ℝ) - (A \ I).card ≤ B) (two : 2*((A \ I).card : ℝ) ≤ B) :
    d * (internalArcs F A - ((A \ I).card : ℝ)^2) ≤
      B * ((∑ x ∈ A, a x) - (A \ I).card * w) := by
  let C := A \ I
  let U := I \ C.image f
  have s₁ : 0 ≤ ∑ x ∈ C, pairSlack a f w x := sum_nonneg fun _ hx => p.paid s hx
  have s₂ : 0 ≤ ∑ y ∈ U, a y :=
    sum_nonneg fun _ hy => p.nonneg _ (s.stable.sub (mem_sdiff.mp hy).1)
  have fit : (C.card : ℝ) + 2*U.card ≤ B := by
    unfold U C
    linarith only [s.unmatched_card,one]
  have mp := mul_le_mul_of_nonneg_right fit s₁
  have up := mul_le_mul_of_nonneg_right two s₂
  have left := p.matched_sum s le col hd
  have right := p.unmatched_sum s
  dsimp only at left right
  unfold U C at mp up
  rw [s.pair_decomposition le,← s.slack_sum a w]
  linarith only [left,right,mp,up]

theorem CoverMatch.arc_cap (s : CoverMatch G A I f)
    (le : F ≤ G) (col : BinaryOn G A b) :
    internalArcs F A ≤ 2*((A \ I).card : ℝ)*I.card := by
  let C := A \ I
  let U := I \ C.image f
  have cap := sum_le_sum (s := C) fun x hx => sum_le_sum (s := C) fun y hy =>
    (show pairEntry F f x y ≤ 2 from (s.pair_entry le col hx hy).elim
      (fun e => e.trans (by norm_num)) (fun e => e.1.le))
  have bound := sum_le_sum (s := C) fun x _ => sum_le_sum (s := U) fun y _ =>
    (show edgeEntry F x y ≤ 1 by unfold edgeEntry; split <;> norm_num)
  simp only [sum_const,nsmul_eq_mul,mul_one] at cap bound
  have size := congrArg (fun t : ℝ => 2*(C.card : ℝ)*t) s.unmatched_card
  unfold U C at *
  rw [s.pair_decomposition le]
  linarith only [cap,bound,size]

end Erdos917
