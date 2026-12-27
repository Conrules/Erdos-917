import Erdos917.RootedScores
import Erdos917.RootedLower

/-!
# Abundant triangles for which all three products are large
-/

namespace Erdos917.Rooted
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {w d r : ℝ}

theorem product_cover (G F : SimpleGraph V) (w : ℝ) :
    triangleSum F (fun _ _ _ => 1) ≤
      triangleSum F (keep G F w) + 3*triangleSum F (mark G F w) := by
  let f := mark G F w
  have raw : triangleSum F (fun _ _ _ => 1) ≤
      triangleSum F (fun v a y => keep G F w v a y+f v a y+f a y v+f y v a) :=
    sum_le_sum fun v _ => sum_le_sum fun a _ => sum_le_sum fun y _ => cover G F w v a y
  have first := triangleSum_cycle F f
  have second := triangleSum_cycle F (fun v a y => f y v a)
  have t : triangleSum F (fun v a y => f a y v) = triangleSum F f :=
    (first.trans second).symm
  rw [triangleSum_add,triangleSum_add,triangleSum_add,t,← first] at raw
  unfold f at raw
  linarith only [raw]

theorem product_triangles (crit : EdgeCritical G 5) (le : F ≤ G)
    (hr : 0 ≤ r) (h : r*Fintype.card V ≤ (arcs F).card)
    (hw : 0 ≤ w) (hd : 0 < d) (fit : w*(Fintype.card V : ℝ)^2 ≤ d^3) :
    (2*r-Fintype.card V-3*d)*(arcs F).card ≤ triangleSum F (keep G F w) := by
  linarith only [product_cover G F w,average_triangles hr h,mark_bound crit le hw hd fit]

theorem abundant [DecidableRel F.Adj] {ε : ℝ} (crit : EdgeCritical G 5) (le : F ≤ G)
    (pos : 0 < ε) (np : 0 < Fintype.card V)
    (dense : (1/4+ε)*(Fintype.card V : ℝ)^2 ≤ F.edgeFinset.card) :
    2*ε*Fintype.card V*F.edgeFinset.card ≤
      triangleSum F (keep G F (ε^3*Fintype.card V)) := by
  let n := (Fintype.card V : ℝ)
  have ar : ((arcs F).card : ℝ) = 2*F.edgeFinset.card := by exact_mod_cast arcs_edges F
  have h : (1/2+2*ε)*n*Fintype.card V ≤ (arcs F).card := by
    unfold n
    linarith only [ar,dense]
  have hn : 0 < n := Nat.cast_pos.mpr np
  have b := product_triangles crit le (r:=(1/2+2*ε)*n) (w:=ε^3*n) (by positivity) h
    (by positivity) (mul_pos pos hn) (by unfold n; exact le_of_eq (by ring))
  rw [ar] at b
  unfold n at b
  linarith only [b]

end Erdos917.Rooted
