import Erdos917.RootedAnchored
import Erdos917.RootedWitness

/-!
# Matching sizes on the three links of a triangle
-/

namespace Erdos917.Rooted
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v a y : V} {w : ℝ}

theorem anchored_scale (crit : EdgeCritical G 5) (le : F ≤ G) (va : F.Adj v a) :
    ∃ m, Anchored G (link F v a) m ∧ edgeScale G F v a ≤ 12*(m:ℝ)+3 := by
  obtain ⟨m,p,h⟩ := from_link crit le va
  refine ⟨m,p,?_⟩
  have hh : (width G (link F v a) : ℝ) ≤ 12*(m:ℝ)+1 := by exact_mod_cast h
  unfold edgeScale scale
  linarith only [hh]

theorem three_matchings (crit : EdgeCritical G 5) (le : F ≤ G)
    (va : F.Adj v a) (ay : F.Adj a y) (yv : F.Adj y v)
    (h : passes G F w v a y) :
    ∃ i j k, Anchored G (link F v a) i ∧ Anchored G (link F a y) j ∧
      Anchored G (link F y v) k ∧ w < (12*(i:ℝ)+3)*(12*(j:ℝ)+3) ∧
      w < (12*(j:ℝ)+3)*(12*(k:ℝ)+3) ∧ w < (12*(k:ℝ)+3)*(12*(i:ℝ)+3) := by
  obtain ⟨i,hi,si⟩ := anchored_scale crit le va
  obtain ⟨j,hj,sj⟩ := anchored_scale crit le ay
  obtain ⟨k,hk,sk⟩ := anchored_scale crit le yv
  unfold passes at h
  rw [edgeScale_swap G F a v,edgeScale_swap G F y a,edgeScale_swap G F v y] at h
  exact ⟨i,j,k,hi,hj,hk,
    h.2.1.trans_le (mul_le_mul si sj (scale_pos _ _).le (by positivity)),
    h.2.2.trans_le (mul_le_mul sj sk (scale_pos _ _).le (by positivity)),
    h.1.trans_le (mul_le_mul sk si (scale_pos _ _).le (by positivity))⟩

theorem one_large {i j t : ℕ} (bound : (12*(t:ℝ)+3)^2 ≤ w)
    (big : w < (12*(i:ℝ)+3)*(12*(j:ℝ)+3)) : t < i ∨ t < j := by
  by_contra! bad
  apply (not_le.mpr big)
  apply le_trans _ bound
  rw [sq]
  gcongr
  · exact bad.1
  exact bad.2

end Erdos917.Rooted
