import Erdos917.RootedTriangles

/-!
# Three pairwise tests on the common neighborhoods of a triangle
-/

namespace Erdos917.Rooted
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {w d : ℝ}

noncomputable def edgeScale (G F : SimpleGraph V) (v a : V) : ℝ :=
  scale G (link F v a)

theorem edgeScale_swap (G F : SimpleGraph V) (v a : V) :
    edgeScale G F v a = edgeScale G F a v := by
  unfold edgeScale
  rw [link_symm F v a]

noncomputable def mark (G F : SimpleGraph V) (w : ℝ) (v a y : V) : ℝ :=
  if edgeScale G F v y * edgeScale G F v a ≤ w then 1 else 0

def passes (G F : SimpleGraph V) (w : ℝ) (v a y : V) : Prop :=
  w < edgeScale G F v y * edgeScale G F v a ∧
  w < edgeScale G F a v * edgeScale G F a y ∧
  w < edgeScale G F y a * edgeScale G F y v

noncomputable def keep (G F : SimpleGraph V) (w : ℝ) (v a y : V) : ℝ :=
  if passes G F w v a y then 1 else 0

theorem cover (G F : SimpleGraph V) (w : ℝ) (v a y : V) :
    1 ≤ keep G F w v a y +
      mark G F w v a y + mark G F w a y v + mark G F w y v a := by
  unfold keep mark passes
  split_ifs <;> norm_num
  grind

theorem mark_row (G F : SimpleGraph V) (w : ℝ) (v a : V) :
    ∑ y ∈ link F v a, mark G F w v a y =
      (low G F (outNbr F v) w a).card := by
  unfold mark
  rw [sum_boole]
  congr 2
  unfold low little edgeScale
  simp_rw [within_link]

theorem mark_bound (crit : EdgeCritical G 5) (le : F ≤ G) (hw : 0 ≤ w)
    (hd : 0 < d) (fit : w*(Fintype.card V : ℝ)^2 ≤ d^3) :
    triangleSum F (mark G F w) ≤ d*(arcs F).card := by
  unfold triangleSum
  simp_rw [mark_row]
  rw [arcs_count,Nat.cast_sum,mul_sum]
  refine sum_le_sum fun v _ => low_bound crit le (v:=v) ?_ hw hd ?_
  · exact fun _ ha => (mem_outNbr G).mpr (le ((mem_outNbr F).mp ha))
  exact le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_univ _)) 2) hw) fit

end Erdos917.Rooted
