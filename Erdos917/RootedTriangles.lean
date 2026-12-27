import Erdos917.RootedProducts
import Erdos917.EdgeDeficit

/-!
# Ordered triangles and their three choices of root
-/

namespace Erdos917.Rooted
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v a y : V}

theorem within_link (F : SimpleGraph V) (v a : V) :
    within F (outNbr F v) a = link F v a := by
  ext
  simp

noncomputable def triangleSum (F : SimpleGraph V) (f : V → V → V → ℝ) : ℝ :=
  ∑ v, ∑ a ∈ outNbr F v, ∑ y ∈ link F v a, f v a y

theorem triangleSum_left (F : SimpleGraph V) (f : V → V → V → ℝ) :
    triangleSum F f = triangleSum F (fun v a y => f a v y) := by
  have rev := sum_reverse (R:=F.Adj) (fun _ _ e => e.symm)
    (fun v a => ∑ y ∈ link F v a, f v a y)
  unfold triangleSum
  apply rev.trans
  refine sum_congr rfl fun v _ => sum_congr rfl fun a _ => ?_
  rw [link_symm F a v]

theorem triangleSum_right (F : SimpleGraph V) (f : V → V → V → ℝ) :
    triangleSum F f = triangleSum F (fun v a y => f v y a) := by
  unfold triangleSum
  refine sum_congr rfl fun v _ => ?_
  simp_rw [← within_link]
  simp only [within,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun y _ => ?_
  rw [F.adj_comm y a]

theorem triangleSum_cycle (F : SimpleGraph V) (f : V → V → V → ℝ) :
    triangleSum F f = triangleSum F (fun v a y => f y v a) :=
  (triangleSum_left F f).trans (triangleSum_right F (fun v a y => f a v y))

theorem triangleSum_add (F : SimpleGraph V) (f g : V → V → V → ℝ) :
    triangleSum F (fun v a y => f v a y+g v a y) = triangleSum F f + triangleSum F g := by
  simp only [triangleSum,sum_add_distrib]

end Erdos917.Rooted
