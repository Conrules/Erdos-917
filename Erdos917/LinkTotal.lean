import Erdos917.LinkThin
import Erdos917.RootedLower

/-!
# Counting triangles with a pair of small mixed products
-/

namespace Erdos917.Avoiding
open Finset SimpleGraph EdgeRows Rooted
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {t : ℕ} {δ p : ℝ}

noncomputable def penalty (G F : SimpleGraph V) (t : ℕ) (w : ℝ) (v a b : V) : ℝ :=
  if LightPair G (link F v b) (link F v a) t w then 1 else 0

theorem penalty_at (G F : SimpleGraph V) (v : V) (t : ℕ) (w : ℝ) :
    (∑ a ∈ outNbr F v, ∑ b ∈ link F v a, penalty G F t w v a b) =
      internalArcs (thin G F v t w) (outNbr F v) := by
  rw [← internal_degree_sum]
  apply sum_congr rfl
  intro a _
  have eq : (link F v a).filter (fun b =>
      LightPair G (link F v b) (link F v a) t w) =
      within (thin G F v t w) (outNbr F v) a := by
    ext b
    simp only [mem_filter,mem_link,mem_within,mem_outNbr,thin,and_assoc]
  unfold penalty
  rw [sum_boole,eq]
  rfl

theorem penalty_total (crit : EdgeCritical G 5) (le : F ≤ G)
    (pos : 0 < δ) (hp : 0 < p)
    (gap : 2*δ*Fintype.card V + 8*(t:ℝ)+2 < p^3*Fintype.card V) :
    triangleSum F (penalty G F t (δ^2*Fintype.card V)) ≤ 6*p*(Fintype.card V:ℝ)^3 := by
  have all := sum_le_sum (s:=univ) fun v _ => thin_arcs crit le pos hp gap v
  unfold triangleSum
  simp_rw [penalty_at]
  rw [sum_const,nsmul_eq_mul,card_univ] at all
  linarith only [all]

/-- None of the three choices of root permits such a pair of local windows. -/
def Resistant (G F : SimpleGraph V) (t : ℕ) (w : ℝ) (v a b : V) : Prop :=
  ¬ LightPair G (link F v b) (link F v a) t w ∧
  ¬ LightPair G (link F a v) (link F a b) t w ∧
  ¬ LightPair G (link F b a) (link F b v) t w

noncomputable def survivors (G F : SimpleGraph V) (t : ℕ) (w : ℝ) (v a b : V) : ℝ :=
  if Resistant G F t w v a b then 1 else 0

theorem account_triangle (G F : SimpleGraph V) (t : ℕ) (w : ℝ) (v a b : V) :
    1 ≤ survivors G F t w v a b +
      penalty G F t w v a b + penalty G F t w a b v + penalty G F t w b v a := by
  unfold survivors penalty Resistant
  split_ifs <;> norm_num
  grind

end Erdos917.Avoiding
