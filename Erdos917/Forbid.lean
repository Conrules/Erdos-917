import Erdos917.TriangleLoss
import Erdos917.Choice

/-!
# A strict bound below one third on the retained subgraph

The choice estimates put all three anchors within the scope of
the same cover threshold. The row losses at the first two anchors
are both too small to pay for the resulting product.
-/

namespace Erdos917
open SimpleGraph Finset

variable {V : Type*} [Fintype V] {F G : SimpleGraph V} {a b c : V} {p : ℕ}

theorem fits_of_cost (ok : 3 * (p : ℝ) + 4 +
    2 * ((overlap F a b : ℝ) + overlap F a c) ≤ cost F 2 a) :
    Fits F a b c p := by
  unfold Fits
  unfold cost at ok
  have bound : 3 * (p : ℝ) + 2 + 2 * ((overlap F a b : ℝ) + overlap F a c) ≤
      (lack F a : ℝ) := by linarith only [ok]
  exact_mod_cast bound

theorem row_too_small (low : scaleN V / 15 ≤ (p : ℝ))
    (s : anchorScore F a ≤ 0.00435 * scaleN V ^ 2) : rowLoss F a < p^2 := by
  have pos := scaleN_pos V
  have sq := pow_le_pow_left₀ (by positivity) low 2
  have gap : (rowLoss F a : ℝ) < (p : ℝ)^2 := by
    linarith only [sq,s,row_le_score F a,pow_pos pos 2]
  exact_mod_cast gap

theorem Narrow.not_low (nar : Narrow G F) (crit : EdgeCritical G 5) (le : F ≤ G)
    (big : 10000 ≤ scaleN V) : ¬ LowTotal F := by
  intro cheap
  obtain ⟨x,y,pair⟩ := cheap.pair big
  obtain ⟨z,xz,yz,sum,last⟩ := pair.third cheap
  have pos := scaleN_pos V
  let k := ⌈scaleN V / 15⌉₊
  have low : scaleN V / 15 ≤ (k : ℝ) := Nat.le_ceil _
  have high : (k : ℝ) < scaleN V / 15 + 1 := Nat.ceil_lt_add_one (by positivity)
  have thresh : 3 * (k : ℝ) + 4 ≤ 0.201 * scaleN V := by linarith only [big,high]
  have hx : Fits F x y z k := by
    apply fits_of_cost
    linarith only [(first_cost F x pair.first).1,thresh,pair.shared,sum,pos,
      Nat.cast_nonneg (α := ℝ) (overlap F y z)]
  have hy : Fits F y x z k := by
    apply fits_of_cost
    rw [overlap_symm F y x]
    linarith only [(second_cost F y pair.second).1,thresh,pair.shared,sum,pos,
      Nat.cast_nonneg (α := ℝ) (overlap F x z)]
  have hz : Fits F z x y k := by
    apply fits_of_cost
    rw [overlap_symm F z x,overlap_symm F z y]
    linarith only [last,thresh,pos]
  rcases nar.two_rows crit le pair.adj xz yz hx hy hz with u | v
  · exact (row_too_small low (a := x) (F := F)
      (by linarith only [pair.first,sq_nonneg (scaleN V)])).not_ge u
  · exact (row_too_small low pair.second).not_ge v

/-- A finite bound for every sufficiently large narrow subgraph.
The coefficient counts oriented edges. -/
theorem Narrow.strict_arcs (nar : Narrow G F) (crit : EdgeCritical G 5) (le : F ≤ G)
    (big : 10000 ≤ scaleN V) :
    ((arcs F).card : ℝ) < 0.6659 * scaleN V ^ 2 := by
  by_contra! high
  apply nar.not_low crit le big
  exact (nar.links crit le).score_bound.trans (by
    linarith only [mul_le_mul_of_nonneg_left high (scaleN_pos V).le])

end Erdos917
