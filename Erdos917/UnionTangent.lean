import Erdos917.UnionCount

/-!
# A quadratic inequality for a family of disjoint pairs

Choose a pair of minimum combined excess. Its price is constrained
both by all the pairs and by its two neighborhoods together.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

open EdgeRows

theorem union_square {r h v d B t : ℝ} (price : h*v ≤ B)
    (pay : (d-v)*(r-v) ≤ B) (ht : 0 ≤ t) :
    0 ≤ 4*t*(1+t)*B+(h+t*(r-d))^2-4*t*h*r := by
  linarith only [sq_nonneg (h+t*(r-d)-2*t*(r-v)),
    mul_le_mul_of_nonneg_left price ht, mul_le_mul_of_nonneg_left pay (sq_nonneg t)]

theorem union_tangent {r h d B t j l : ℝ} (non : 0 ≤ B)
    (pay : 0 < h → 0 < r → ∃ v : ℝ, h*v ≤ B ∧ (d-v)*(r-v) ≤ B)
    (ht : 0 ≤ t) (hj : 0 ≤ j) (hl : 0 ≤ l) :
    0 ≤ j*(4*t*(1+t)*B+(h+t*(r-d))^2-4*t*h*r)+t*(l-j*r-h)^2 := by
  by_cases big : 0 < h ∧ 0 < r
  · obtain ⟨v,a,b⟩ := pay big.1 big.2
    exact add_nonneg (mul_nonneg hj (union_square a b ht)) (mul_nonneg ht (sq_nonneg _))
  have base : 0 ≤ j*(4*t*(1+t)*B+(h+t*(r-d))^2) := by positivity
  by_cases same : 0 < h*r
  · have neg : h < 0 ∧ r < 0 := (mul_pos_iff.mp same).resolve_left big
    have sign := add_nonpos (mul_nonpos_of_nonneg_of_nonpos hj neg.2.le) neg.1.le
    linarith only [base,mul_nonneg ht (sq_nonneg (j*r-h)),mul_nonneg ht (sq_nonneg l),
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht hl) sign]
  linarith only [base,mul_nonneg ht (sq_nonneg (l-j*r-h)),
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht hj) (not_lt.mp same)]

variable {V : Type*} [Fintype V] {F : SimpleGraph V} {W E : Finset V}
    {p : V → V} {e : V → ℝ} {h r B d : ℝ}

theorem disjoint_pair_pay (sub : E ⊆ W) (dest : ∀ z ∈ E, p z ∈ W)
    (sep : Disjoint E (E.image p)) (inj : Set.InjOn p E)
    (non : ∀ z ∈ W, 0 ≤ e z) (amt : (∑ z ∈ W, e z) ≤ B)
    (size : h ≤ (E.card : ℝ))
    (count : ∀ x ∈ E, d ≤ (Fintype.card V : ℝ)+8+W.card-
      (cost F 4 x+cost F 4 (p x)+(link F x (p x)).card)+(e x+e (p x)))
    (price : ∀ x ∈ E, ∀ z ∈ W, F.Adj x z ∨ F.Adj (p x) z → r ≤ e z+(e x+e (p x)))
    (big : 0 < h) (_ : 0 < r) :
    ∃ v : ℝ, h*v ≤ B ∧ (d-v)*(r-v) ≤ B := by
  have hit : E.Nonempty := card_pos.mp (by exact_mod_cast big.trans_le size)
  obtain ⟨x,hx,least⟩ := exists_min_image E (fun z => e z+e (p z)) hit
  let v := e x+e (p x)
  have sum : ∑ _z ∈ E, v ≤ ∑ z ∈ E, (e z+e (p z)) :=
    sum_le_sum fun z hz => least z hz
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← sum_image inj,← sum_union sep] at sum
  have incl : E ∪ E.image p ⊆ W :=
    union_subset sub (image_subset_iff.mpr dest)
  have pay : h*v ≤ B := by
    have pos := add_nonneg (non _ (sub hx)) (non _ (dest x hx))
    exact (mul_le_mul_of_nonneg_right size pos).trans (sum.trans
      ((sum_le_sum_of_subset_of_nonneg incl fun z hz _ => non z hz).trans amt))
  rcases le_total v r with low | high
  · exact ⟨v,pay,(neighbor_union_pay non (count x hx) (price x hx) low).trans amt⟩
  exact ⟨r,(mul_le_mul_of_nonneg_left high big.le).trans pay,
    by rw [sub_self,mul_zero]; exact (sum_nonneg non).trans amt⟩

end Erdos917
