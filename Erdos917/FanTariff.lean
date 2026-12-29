import Erdos917.FanBudget
import Erdos917.PriceDemand

/-!
# Splitting the prices for an internal edge at two cost floors
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y : V}
    {A B C D Q P W R I J : Finset V} {i j k : ℕ} {Z H T L M s t α β r w d u : ℝ}

structure FanTariff (G F : SimpleGraph V) (b : V) (D K : Finset V)
    (α d r s : ℝ) : Prop where
  high : D ⊆ outNbr F b
  cover : K ⊆ D
  quiet : ∀ x ∈ D, x ∉ K → ∀ y ∈ D, y ∉ K → ¬G.Adj x y
  first : ∀ x ∈ outNbr F b, x ∉ D → α ≤ cost F 4 x
  second : ∀ x ∈ D, d ≤ cost F 4 x
  ordered : α ≤ d
  lower : 0 ≤ r
  rates : r ≤ s

variable {K : Finset V}

noncomputable def fanValue (F : SimpleGraph V) (D K : Finset V)
    (α d r s : ℝ) (x : V) : ℝ :=
  (if x ∈ D then s*(cost F 4 x-d) else r*(cost F 4 x-α)) + if x ∈ K then 1 else 0

theorem FanTariff.mass (p : FanTariff G F b D K α d r s) :
    ∑ x ∈ outNbr F b, fanValue F D K α d r s x =
      r*extraCost F (outNbr F b \ D) α+s*extraCost F D d+K.card := by
  have eq (x) :
      (if x ∈ D then s*(cost F 4 x-d) else r*(cost F 4 x-α)) =
      (if x ∉ D then r*(cost F 4 x-α) else 0)+(if x ∈ D then s*(cost F 4 x-d) else 0) := by
    by_cases h : x ∈ D <;> simp [h]
  have one : (outNbr F b).filter (· ∈ D) = D := by
    ext x
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨p.high h,h⟩⟩
  have two : (outNbr F b).filter (· ∈ K) = K := by
    ext x
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨p.high (p.cover h),h⟩⟩
  have rest : (outNbr F b).filter (· ∉ D) = outNbr F b \ D := by ext x; simp
  unfold fanValue extraCost
  simp only [eq,sum_add_distrib,← sum_filter,one,two,rest,← mul_sum,sum_const,nsmul_eq_mul,mul_one]

theorem FanTariff.basic (p : FanTariff G F b D K α d r s) (hx : x ∈ outNbr F b) :
    let u := fanValue F D K α d r s x
    0 ≤ u ∧ (x ∈ K → 1 ≤ u) ∧ r*(cost F 4 x-d) ≤ u ∧
      (x ∉ D → r*(cost F 4 x-α) ≤ u) ∧ (x ∈ D → s*(cost F 4 x-d) ≤ u) := by
  intro u
  have low : (if x ∈ K then (1:ℝ) else 0) ≥ 0 := by split <;> norm_num
  unfold u fanValue
  by_cases h : x ∈ D
  · rw [if_pos h]
    have pos := sub_nonneg.mpr (p.second _ h)
    have pay := mul_nonneg (p.lower.trans p.rates) pos
    refine ⟨add_nonneg pay low,fun i => ?_,?_,fun no => (no h).elim,fun _ => le_add_of_nonneg_right low⟩
    · rw [if_pos i]
      exact le_add_of_nonneg_left pay
    exact (mul_le_mul_of_nonneg_right p.rates pos).trans (le_add_of_nonneg_right low)
  rw [if_neg h]
  have pay := mul_nonneg p.lower (sub_nonneg.mpr (p.first _ hx h))
  exact ⟨add_nonneg pay low,fun i => (h (p.cover i)).elim,
    (mul_le_mul_of_nonneg_left (sub_le_sub_left p.ordered _) p.lower).trans
      (le_add_of_nonneg_right low),fun _ => le_add_of_nonneg_right low,fun i => (h i).elim⟩

end Erdos917
