import Erdos917.RootedRow
import Erdos917.RootedCubic

/-!
# Number of ordered pairs with small product of the two local scales
-/

namespace Erdos917.Rooted
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {H : Finset V} {v a y : V} {w d : ℝ}

def little (G F : SimpleGraph V) (H : Finset V) (w : ℝ) (a y : V) : Prop :=
  scale G (within F H y)*scale G (within F H a) ≤ w

theorem little_swap (G F : SimpleGraph V) (H : Finset V) (w : ℝ) (a y : V) :
    little G F H w a y ↔ little G F H w y a := by
  unfold little
  rw [mul_comm]

noncomputable def low (G F : SimpleGraph V) (H : Finset V) (w : ℝ) (a : V) :=
  (within F H a).filter (little G F H w a)

theorem mem_low : y ∈ low G F H w a ↔
    y ∈ H ∧ F.Adj a y ∧ scale G (within F H y)*scale G (within F H a) ≤ w := by
  simp only [low,little,mem_filter,mem_within,and_assoc]

theorem low_flip (G F : SimpleGraph V) (H : Finset V) (w : ℝ) (f : V → ℝ) :
    ∑ a ∈ H, ∑ y ∈ low G F H w a, f y =
      ∑ y ∈ H, ((low G F H w y).card : ℝ)*f y := by
  simp_rw [← nsmul_eq_mul,← sum_const]
  simp only [low,sum_filter]
  simp only [within,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun a _ => ?_
  rw [F.adj_comm a y,little_swap G F H w a y]

theorem low_cost (mem : y ∈ low G F H w a) :
    deg F H y^2 ≤ w * weight G F H a y := by
  have bound := (mem_low.mp mem).2.2
  have pos := mul_pos (scale_pos G (within F H y)) (scale_pos G (within F H a))
  apply le_trans _ (mul_le_mul_of_nonneg_right bound (weight_nonneg G F H a y))
  rw [weight,mul_div_cancel₀ _ pos.ne']

variable [Fintype V]

theorem low_row (crit : EdgeCritical G 5) (le : F ≤ G)
    (sub : H ⊆ outNbr G v) (hw : 0 ≤ w) (ha : a ∈ H) :
    ∑ y ∈ low G F H w a, deg F H y^2 ≤ w*(H.card : ℝ)^2 := by
  apply le_trans (sum_le_sum fun _ hy => low_cost (G:=G) (F:=F) (w:=w) (H:=H) (a:=a) hy)
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (row_bound crit le sub ha)) hw
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ => weight_nonneg _ _ _ _ _

end Erdos917.Rooted
