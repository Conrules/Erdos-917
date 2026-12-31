import Erdos917.DrawAggregate

/-!
# Selecting a sample by three inequalities under a common weight
-/

namespace Erdos917.Selector
open Finset SimpleGraph
open scoped Classical

noncomputable section

variable {S : Type*} [Fintype S] {x y z : S → ℝ} {T u v w : ℝ}

theorem balanced (ht : 0 < T) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (enough : (Fintype.card S:ℝ)*T ≤ u*∑ a, x a) (positive : 0 < Fintype.card S)
    (ceiling : ∀ a, x a ≤ T) (ny : ∀ a, 0 ≤ y a) (nz : ∀ a, 0 ≤ z a)
    (first : (∑ a, y a) ≤ v*∑ a, x a)
    (second : (∑ a, z a) ≤ (Fintype.card S:ℝ)*w) :
    ∃ a, T ≤ 4*u*x a ∧ y a ≤ 4*v*x a ∧ z a ≤ 4*w*u := by
  by_contra no
  have point (a : S) (_ : a ∈ univ) :
      4*x a ≤ T/u + y a/v + T*z a/(w*u) := by
    have g : 0 ≤ T/u := by positivity
    have h : 0 ≤ y a/v := div_nonneg (ny a) hv.le
    have i : 0 ≤ T*z a/(w*u) := div_nonneg (mul_nonneg ht.le (nz a)) (by positivity)
    by_cases e : T ≤ 4*u*x a
    · by_cases f : y a ≤ 4*v*x a
      · have q : 4*w*u < z a := lt_of_not_ge (fun r => no ⟨a,e,f,r⟩)
        refine le_add_of_nonneg_of_le (add_nonneg g h) ?_
        rw [le_div_iff₀ (by positivity : 0 < w*u)]
        linarith only [mul_le_mul_of_nonneg_left q.le ht.le,
          mul_le_mul_of_nonneg_right (ceiling a) (by positivity : 0 ≤ w*u)]
      have high : 4*x a ≤ y a/v := (le_div_iff₀ hv).mpr (by linarith only [f])
      linarith only [high,g,i]
    have high : 4*x a ≤ T/u := (le_div_iff₀ hu).mpr (by linarith only [e])
    linarith only [high,h,i]
  have total := sum_le_sum point
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,
    ← sum_div,← sum_div,← mul_sum] at total
  have a : (Fintype.card S:ℝ)*(T/u) ≤ ∑ a, x a := by
    rw [← mul_div_assoc,div_le_iff₀ hu]
    linarith only [enough]
  have b : (∑ a, y a)/v ≤ ∑ a, x a := (div_le_iff₀ hv).mpr (by linarith only [first])
  have c : T*(∑ a, z a)/(w*u) ≤ ∑ a, x a := by
    rw [div_le_iff₀ (by positivity : 0 < w*u)]
    linarith only [mul_le_mul_of_nonneg_left second ht.le,
      mul_le_mul_of_nonneg_right enough hw.le]
  have pos : 0 < (Fintype.card S:ℝ)*(T/u) := by positivity
  linarith only [a,b,c,total,pos]

end

end Erdos917.Selector
