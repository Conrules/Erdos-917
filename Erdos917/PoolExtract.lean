import Erdos917.PoolReserve

/-!
# A simultaneous bound on the excluded rows
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y : V}
    {A W X D U B I : Finset V} {α β d L R w t m T H p q : ℝ}

theorem PoolReserve.extract (res : PoolReserve F W α m w T)
    (dis : Disjoint W D) (fit : (W.card:ℝ) ≤ α)
    (budget : extraCost F W α-m*w ≤ H)
    (pt : 0 ≤ t) (fee : 2*t ≤ T)
    (cap : H < (L-(α-W.card+m)-t)*T) :
    ∃ K ⊆ W, (∀ x ∈ K, cost F 4 x-α < t) ∧
      (∀ x ∈ K, (lackIn F D x:ℝ) < L) ∧
      ((W.card:ℝ)-2*m-K.card)*t ≤ H := by
  let A := W.filter (fun x => t ≤ cost F 4 x-α ∨ L ≤ (lackIn F D x:ℝ))
  have sub : A ⊆ W := filter_subset _ _
  have good (x) (hx : x ∈ W \ A) : cost F 4 x-α < t ∧ (lackIn F D x:ℝ) < L := by
    obtain ⟨hw,ha⟩ := mem_sdiff.mp hx
    exact ⟨lt_of_not_ge fun h => ha (mem_filter.mpr ⟨hw,Or.inl h⟩),
      lt_of_not_ge fun h => ha (mem_filter.mpr ⟨hw,Or.inr h⟩)⟩
  refine ⟨W \ A,sdiff_subset,fun x hx => (good x hx).1,fun x hx => (good x hx).2,?_⟩
  rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
  have pH : 0 ≤ H := by
    have z := pool_tail res.non (le_refl (0:ℝ)) (Subset.refl W)
      (fun y hy => sub_nonneg.mpr (res.non y hy))
    linarith only [z,res.prior 0 le_rfl,budget]
  by_cases costly : ∀ x ∈ A, t ≤ cost F 4 x-α
  · have sum := pool_tail res.non pt sub costly
    linarith only [sum,res.prior t pt,budget]
  push Not at costly
  obtain ⟨u,hu,lt⟩ := costly
  obtain ⟨x,hx,low⟩ := exists_min_image A (fun y => cost F 4 y-α) ⟨u,hu⟩
  let r := cost F 4 x-α
  have less : r < t := (low u hu).trans_lt lt
  have high : L ≤ (lackIn F D x:ℝ) := (mem_filter.mp hx).2.resolve_left (not_le.mpr less)
  have nr : 0 ≤ r := sub_nonneg.mpr (res.non x (sub hx))
  have row := res.row x (sub hx) r nr (by linarith only [less,fee]) le_rfl
  have sum := pool_tail res.non nr sub low
  have deg := demand_cap F dis fit (res.non x (sub hx))
  have lim : truncated F W D x ≤ ((W.filter (F.Adj x)).card:ℝ) := min_le_left _ _
  have d : L-(α-W.card+m)-r ≤ ((W.filter (F.Adj x)).card:ℝ)-m := by
    unfold r
    linarith only [high,deg,lim]
  have pf : 0 < T-2*r := by linarith only [less,fee]
  have result := pool_tail_cost (k:=(A.card:ℝ)-2*m) nr less pH fee cap
    (by linarith only [sum,row,budget,mul_le_mul_of_nonneg_right d pf.le])
  linarith only [result]

end Erdos917
