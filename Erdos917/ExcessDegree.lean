import Erdos917.Internal
import Erdos917.PairSum

/-!
# Dividing the excess by internal degree

For an edge with endpoint excesses p and q, write k and l for
the two internal degrees. The opposite endpoints give bounds
2k ≤ d+q and 2l ≤ d+p. Redistributing each excess uniformly over
its own edges makes it possible to use both bounds together.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

theorem pair_excess {p q d w k l : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hd : 0 < d)
    (hw : 0 < w) (large : w ≤ p+q) (hk : 0 < k) (hl : 0 < l)
    (K : 2*k ≤ d+q) (L : 2*l ≤ d+p) :
    4*w ≤ (2*d+w)*(p/k + q/l) := by
  have dp := add_pos_of_pos_of_nonneg hd hp
  have dq := add_pos_of_pos_of_nonneg hd hq
  have a : 2*p/(d+q) ≤ p/k := by
    rw [div_le_div_iff₀ dq hk]
    linarith only [mul_le_mul_of_nonneg_right K hp]
  have b : 2*q/(d+p) ≤ q/l := by
    rw [div_le_div_iff₀ dp hl]
    linarith only [mul_le_mul_of_nonneg_right L hq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add a b) (by linarith))
  field_simp
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr large) hd.le)
    (show 0 ≤ 2*d+p+q by linarith),mul_nonneg (add_pos hd hw).le (sq_nonneg (p-q))]

variable {V : Type*} [Fintype V] (F : SimpleGraph V)

omit [Fintype V] in
theorem sum_internal_reverse (A : Finset V) (f : V → ℝ) :
    (∑ x ∈ A, ∑ _y ∈ A.filter (F.Adj x), f x) =
      ∑ x ∈ A, ∑ y ∈ A.filter (F.Adj x), f y := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : F.Adj x y
  · rw [if_pos h,if_pos h.symm]
  rw [if_neg h,if_neg (mt Adj.symm h)]

omit [Fintype V] in
theorem internal_degree_sum (A : Finset V) :
    (∑ x ∈ A, ((A.filter (F.Adj x)).card : ℝ)) = internalArcs F A := by
  have eq (x : V) :
      ((A.filter (F.Adj x)).card : ℝ) + lackIn F A x = A.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := A) (F.Adj x)
  rw [internalArcs,holes,Nat.cast_sum,eq_sub_iff_add_eq,← sum_add_distrib]
  simp only [eq,sum_const,nsmul_eq_mul,sq]

theorem charge_by_degree (A : Finset V) (r : ℝ) {w d : ℝ} (hw : 0 < w) (hd : 0 < d)
    (lower : ∀ x ∈ A, r ≤ cost F 4 x)
    (pay : ∀ x ∈ A, ∀ y ∈ A, F.Adj x y → w ≤ (cost F 4 x-r) + (cost F 4 y-r))
    (cap : ∀ x ∈ A, ∀ y ∈ A, F.Adj x y →
      2 * ((A.filter (F.Adj x)).card : ℝ) ≤ d+(cost F 4 y-r)) :
    2*w * internalArcs F A ≤ (2*d+w) * extraCost F A r := by
  let k (x : V) : ℝ := (A.filter (F.Adj x)).card
  let f (x : V) := (cost F 4 x-r)/k x
  have pos (x y : V) (hy : y ∈ A) (e : F.Adj x y) : 0 < k x := by
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,e⟩⟩)
  have row (x : V) (hx : x ∈ A) :
      (∑ _y ∈ A.filter (F.Adj x), f x) ≤ cost F 4 x-r := by
    rw [sum_const,nsmul_eq_mul]
    change k x * ((cost F 4 x-r)/k x) ≤ cost F 4 x-r
    by_cases zero : k x = 0
    · rw [zero,zero_mul]
      exact sub_nonneg.mpr (lower x hx)
    rw [mul_div_cancel₀ _ zero]
  have raw : (∑ x ∈ A, ∑ _y ∈ A.filter (F.Adj x), (4*w)) ≤
      ∑ x ∈ A, ∑ y ∈ A.filter (F.Adj x), (2*d+w)*(f x+f y) := by
    refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
    obtain ⟨mem,e⟩ := mem_filter.mp hy
    exact pair_excess (sub_nonneg.mpr (lower x hx)) (sub_nonneg.mpr (lower y mem)) hd hw
      (pay _ hx _ mem e) (pos x y mem e) (pos y x hx e.symm)
      (cap _ hx _ mem e) (cap _ mem _ hx e.symm)
  have count : (∑ x ∈ A, ∑ _y ∈ A.filter (F.Adj x), (4*w)) =
      internalArcs F A * (4*w) := by
    simp only [sum_const,nsmul_eq_mul,← sum_mul,internal_degree_sum]
  rw [count] at raw
  simp only [← mul_sum,sum_add_distrib] at raw
  rw [← sum_internal_reverse F A f] at raw
  have bound : (∑ x ∈ A, ∑ _y ∈ A.filter (F.Adj x), f x) ≤ extraCost F A r :=
    sum_le_sum row
  linarith only [raw,mul_le_mul_of_nonneg_left bound (show 0 ≤ 2*d+w by linarith)]

end Erdos917
