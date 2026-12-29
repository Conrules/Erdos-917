import Erdos917.InsideUnion

/-!
# Choose the matching edge with the least surplus before charging its neighbors
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

open Accounts EdgeRows

variable {V : Type*} [Fintype V] {F G : SimpleGraph V} {A I : Finset V} {f : V → V}
    {a : V → ℝ} {P c w d u h b r t : ℝ}


theorem PairWeights.inside_least (p : PairWeights G F A a w d) (s : CoverMatch G A I f)
    (cap : CenterLimit G F P) (hi : ∀ z ∈ A, cost F 4 z - c ≤ a z)
    (count : u ≤ 0.2*(Fintype.card V + 2 : ℝ)+P+A.card-2*c-w)
    (hb : 1 ≤ b) (neg : w < 0 → 2 ≤ b) (low : r ≤ d-w)
    (size : h*b ≤ ((A \ I).card : ℝ)) (pos : 0 < h) :
    let L := (∑ z ∈ A, a z)-(A \ I).card*w
    ∃ v : ℝ, h*v ≤ L ∧ (u-v)*(r-v) ≤ L := by
  intro L
  let C := A \ I
  have big : 0 < h*b := mul_pos pos (zero_lt_one.trans_le hb)
  have hit : C.Nonempty := card_pos.mp (by exact_mod_cast big.trans_le size)
  obtain ⟨x,hx,least⟩ := exists_min_image C (pairSlack a f w) hit
  let v := b*pairSlack a f w x
  have non := p.paid s hx
  have sum : ∑ _z ∈ C, pairSlack a f w x ≤ ∑ z ∈ C, pairSlack a f w z :=
    sum_le_sum fun z hz => least z hz
  rw [sum_const,nsmul_eq_mul] at sum
  have price : h*v ≤ L := by
    unfold v
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right size non).trans (sum.trans (p.cover_slack s))
  obtain ⟨e,he,upper,amt⟩ := p.after_matching s
  rcases le_total v r with small|large
  · have first := p.union_count s cap hi count x hx
    have larger : pairSlack a f w x ≤ v := le_mul_of_one_le_left non hb
    exact ⟨v,price,(neighbor_union_pay he (first.trans (add_le_add le_rfl larger))
      (p.neighbor_price s upper hb neg low x hx) small).trans amt⟩
  refine ⟨r,(mul_le_mul_of_nonneg_left large pos.le).trans price,?_⟩
  rw [sub_self,mul_zero]
  exact (sum_nonneg he).trans amt

theorem PairWeights.inside_square (p : PairWeights G F A a w d) (s : CoverMatch G A I f)
    (cap : CenterLimit G F P) (hi : ∀ z ∈ A, cost F 4 z - c ≤ a z)
    (count : u ≤ 0.2*(Fintype.card V + 2 : ℝ)+P+A.card-2*c-w)
    (hb : 1 ≤ b) (neg : w < 0 → 2 ≤ b) (low : r ≤ d-w)
    (size : h*b ≤ ((A \ I).card : ℝ)) (hn : 0 ≤ h) (ht : 0 ≤ t) :
    let L := (∑ z ∈ A, a z)-(A \ I).card*w
    0 ≤ 4*t*(1+t)*L+(h+t*(r-u))^2-4*t*h*r := by
  intro L
  rcases hn.eq_or_lt with zero|pos
  · have pay : 0 ≤ L := (sum_nonneg fun _ hx => p.paid s hx).trans (p.cover_slack s)
    rw [← zero,mul_zero,zero_mul,sub_zero]
    positivity
  obtain ⟨v,hv,ev⟩ := p.inside_least s cap hi count hb neg low size pos
  exact union_square hv ev ht

end Erdos917
