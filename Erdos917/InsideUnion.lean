import Erdos917.UnionTangent
import Erdos917.HalfShore

/-!
# The two endpoints of a matching edge reach many vertices of their own shore
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

open Accounts EdgeRows

variable {V : Type*} [Fintype V] {F G : SimpleGraph V} {A I : Finset V} {f : V → V}
    {a : V → ℝ} {P c w d u h b r t : ℝ}


omit [Fintype V] in
theorem PairWeights.cover_slack (p : PairWeights G F A a w d) (s : CoverMatch G A I f) :
    (∑ x ∈ A \ I, pairSlack a f w x) ≤ (∑ z ∈ A, a z)-(A \ I).card*w := by
  rw [← s.slack_sum a w]
  exact le_add_of_nonneg_right (sum_nonneg fun _ hy =>
    p.nonneg _ (s.stable.sub (mem_sdiff.mp hy).1))

omit [Fintype V] in
theorem PairWeights.after_matching (p : PairWeights G F A a w d) (s : CoverMatch G A I f) :
    ∃ e : V → ℝ, (∀ z ∈ A, 0 ≤ e z) ∧ (∀ z ∈ A, a z ≤ max w 0 + e z) ∧
      (∑ z ∈ A, e z) ≤ (∑ z ∈ A, a z)-(A \ I).card*w := by
  rcases le_total 0 w with hw|hw
  · obtain ⟨_,_,_,e,non,upper,_,pay⟩ := p.half_reserve s hw
    rw [max_eq_left hw]
    exact ⟨e,non,upper,pay⟩
  rw [max_eq_right hw]
  exact ⟨a,p.nonneg,fun _ _ => by simp,by
    linarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (A \ I).card) hw]⟩

theorem PairWeights.union_count (_p : PairWeights G F A a w d) (s : CoverMatch G A I f)
    (cap : CenterLimit G F P) (hi : ∀ z ∈ A, cost F 4 z - c ≤ a z)
    (count : u ≤ 0.2*(Fintype.card V + 2 : ℝ)+P+A.card-2*c-w)
    (x : V) (hx : x ∈ A \ I) :
    u ≤ (Fintype.card V : ℝ)+8+A.card-
      (cost F 4 x+cost F 4 (f x)+(link F x (f x)).card)+pairSlack a f w x := by
  unfold pairSlack
  linarith only [count,cap _ _ (s.edge x hx),hi x (mem_sdiff.mp hx).1,
    hi _ (s.stable.sub (s.mate x hx))]

omit [Fintype V] in
theorem PairWeights.neighbor_price (p : PairWeights G F A a w d) (s : CoverMatch G A I f)
    {e : V → ℝ} (upper : ∀ z ∈ A, a z ≤ max w 0 + e z)
    (hb : 1 ≤ b) (neg : w < 0 → 2 ≤ b)
    (low : r ≤ d-w) (x : V) (hx : x ∈ A \ I) (z : V) (hz : z ∈ A)
    (adj : F.Adj x z ∨ F.Adj (f x) z) : r ≤ e z+b*pairSlack a f w x := by
  have mx := (mem_sdiff.mp hx).1
  have my := s.stable.sub (s.mate x hx)
  have lo : d ≤ a z+pairSlack a f w x := by
    unfold pairSlack
    rcases adj with h|h
    · linarith only [p.retained x mx z hz h,p.nonneg _ my]
    linarith only [p.retained _ my z hz h,p.nonneg _ mx]
  have bound := upper z hz
  rcases lt_or_ge w 0 with hw|hw
  · rw [max_eq_right hw.le] at bound
    have paid : -w ≤ pairSlack a f w x := by
      unfold pairSlack
      linarith only [p.nonneg _ mx,p.nonneg _ my]
    linarith only [low,lo,bound,paid,mul_le_mul_of_nonneg_right (neg hw) (p.paid s hx)]
  rw [max_eq_left hw] at bound
  linarith only [low,lo,bound,mul_le_mul_of_nonneg_right hb (p.paid s hx)]

end Erdos917
