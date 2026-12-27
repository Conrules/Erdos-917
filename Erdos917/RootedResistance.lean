import Erdos917.RootedRobust

/-!
# A lower bound for ordered triangles resistant to independent link deletions
-/

namespace Erdos917.Rooted
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {w d r : ℝ}

theorem robust_cover (G F : SimpleGraph V) (t : ℕ) (w : ℝ) :
    triangleSum F (fun _ _ _ => 1) ≤
      triangleSum F (strongCount G F t w) + 3*triangleSum F (failure G F t w) := by
  let f := failure G F t w
  have raw : triangleSum F (fun _ _ _ => 1) ≤
      triangleSum F (fun v a y => strongCount G F t w v a y+f v a y+f a y v+f y v a) :=
    sum_le_sum fun v _ => sum_le_sum fun a _ => sum_le_sum fun y _ => cover_strong G F t w v a y
  have first := triangleSum_cycle F f
  have second := triangleSum_cycle F (fun v a y => f y v a)
  have rotate : triangleSum F (fun v a y => f a y v) = triangleSum F f :=
    (first.trans second).symm
  rw [triangleSum_add,triangleSum_add,triangleSum_add,rotate,← first] at raw
  unfold f at raw
  linarith only [raw]

theorem robust_lower (t : ℕ) (crit : EdgeCritical G 5) (le : F ≤ G)
    (hr : 0 ≤ r) (h : r*Fintype.card V ≤ (arcs F).card)
    (hw : 0 ≤ w) (hd : 0 < d) (fit : w*(Fintype.card V : ℝ)^2 ≤ d^3) :
    (2*r-Fintype.card V-3*(d+2*t))*(arcs F).card ≤ triangleSum F (strongCount G F t w) := by
  linarith only [robust_cover G F t w,average_triangles hr h,failure_cost crit le hw hd fit t]

theorem robust_abundant [DecidableRel F.Adj] {ε : ℝ} {t : ℕ}
    (crit : EdgeCritical G 5) (le : F ≤ G) (pos : 0 < ε) (np : 0 < Fintype.card V)
    (budget : (t:ℝ) ≤ ε*Fintype.card V/4)
    (dense : (1/4+ε)*(Fintype.card V : ℝ)^2 ≤ F.edgeFinset.card) :
    2*ε*Fintype.card V*F.edgeFinset.card ≤
      triangleSum F (strongCount G F t ((ε/2)^3*Fintype.card V)) := by
  let n := (Fintype.card V : ℝ)
  have ar : ((arcs F).card : ℝ) = 2*F.edgeFinset.card := by exact_mod_cast arcs_edges F
  have h : (1/2+2*ε)*n*Fintype.card V ≤ (arcs F).card := by
    unfold n
    linarith only [ar,dense]
  have hn : 0 < n := Nat.cast_pos.mpr np
  have b := robust_lower t crit le (r:=(1/2+2*ε)*n) (w:=(ε/2)^3*n) (d:=ε/2*n)
    (by positivity) h (by positivity) (by positivity)
    (by unfold n; exact le_of_eq (by ring))
  rw [ar] at b
  unfold n at b
  linarith only [b,mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg (α:=ℝ) F.edgeFinset.card)]

end Erdos917.Rooted
