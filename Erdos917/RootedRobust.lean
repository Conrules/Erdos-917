import Erdos917.RootedLight

/-!
# Private set products after trimming each link separately
-/

namespace Erdos917.Rooted
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {w d : ℝ}

noncomputable def robust (G F : SimpleGraph V) (t : ℕ) (v a : V) : ℝ :=
  scale G (trimmed G (link F v a) t)

theorem robust_swap (G F : SimpleGraph V) (t : ℕ) (v a : V) :
    robust G F t v a = robust G F t a v := by
  unfold robust
  rw [link_symm F v a]

noncomputable def failure (G F : SimpleGraph V) (t : ℕ) (w : ℝ) (v a y : V) : ℝ :=
  if robust G F t v y * robust G F t v a ≤ w then 1 else 0

theorem failure_cost (crit : EdgeCritical G 5) (le : F ≤ G) (hw : 0 ≤ w)
    (hd : 0 < d) (fit : w*(Fintype.card V : ℝ)^2 ≤ d^3) (t : ℕ) :
    triangleSum F (failure G F t w) ≤ (d+2*t)*(arcs F).card := by
  unfold triangleSum
  rw [arcs_count,Nat.cast_sum,mul_sum]
  refine sum_le_sum fun v _ => ?_
  let L (a : V) := trimmed G (link F v a) t
  have chosen (a : V) (_ : a ∈ outNbr F v) : Trimmed (within F (outNbr F v) a) (L a) t := by
    rw [within_link]
    exact trim_spec _ _ _
  have sub : outNbr F v ⊆ outNbr G v :=
    fun _ ha => (mem_outNbr G).mpr (le ((mem_outNbr F).mp ha))
  have ft : w*((outNbr F v).card : ℝ)^2 ≤ d^3 :=
    le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_univ _)) 2) hw) fit
  have b := light_bound crit le sub hw hd ft chosen
  unfold pairSum at b
  simp_rw [within_link] at b
  exact b

def Strong (G F : SimpleGraph V) (t : ℕ) (w : ℝ) (v a y : V) : Prop :=
  w < robust G F t v y * robust G F t v a ∧
  w < robust G F t a v * robust G F t a y ∧
  w < robust G F t y a * robust G F t y v

noncomputable def strongCount (G F : SimpleGraph V) (t : ℕ) (w : ℝ) (v a y : V) : ℝ :=
  if Strong G F t w v a y then 1 else 0

theorem cover_strong (G F : SimpleGraph V) (t : ℕ) (w : ℝ) (v a y : V) :
    1 ≤ strongCount G F t w v a y +
      failure G F t w v a y + failure G F t w a y v + failure G F t w y v a := by
  unfold strongCount failure Strong
  split_ifs <;> norm_num
  grind

end Erdos917.Rooted
