import Erdos917.OutsideRectangle

/-!
# Counting edges between two vertex sets before and after removing anchors
-/

namespace Erdos917.Avoiding
open Finset SimpleGraph EdgeRows Rooted
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {X Y : Finset V} {x y : V}

noncomputable def hit (G : SimpleGraph V) (x y : V) : ℝ := if G.Adj x y then 1 else 0

theorem hit_symm (G : SimpleGraph V) (x y : V) : hit G x y = hit G y x := by
  rw [hit,hit,G.adj_comm]

theorem hit_nonneg (G : SimpleGraph V) (x y : V) : 0 ≤ hit G x y := by
  unfold hit
  split <;> norm_num

theorem hit_sum (G : SimpleGraph V) (Y : Finset V) (x : V) :
    ∑ y ∈ Y, hit G x y = deg G Y x := by
  simp only [hit,sum_boole,deg,within]

theorem count_degree (G : SimpleGraph V) (X Y : Finset V) :
    count X Y G.Adj = ∑ x ∈ X, deg G Y x :=
  sum_congr rfl fun x _ => hit_sum G Y x

theorem count_symm (G : SimpleGraph V) (X Y : Finset V) :
    count X Y G.Adj = count Y X G.Adj := by
  rw [count_flip]
  unfold count
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [G.adj_comm]

theorem count_erase (G : SimpleGraph V) (Y : Finset V) (mem : x ∈ X) :
    count X Y G.Adj ≤ count (X.erase x) Y G.Adj + (Y.card:ℝ) := by
  rw [count_degree,count_degree,← sum_erase_add _ _ mem]
  exact add_le_add le_rfl (deg_le G Y x)

theorem count_trim [Fintype V] (G : SimpleGraph V) (hx : x ∈ X) (hy : y ∈ Y) :
    count X Y G.Adj ≤ count (X.erase x) (Y.erase y) G.Adj + 2*(Fintype.card V:ℝ) := by
  have a := count_erase G Y hx
  have b := count_erase G (X.erase x) hy
  rw [count_symm G Y,count_symm G (Y.erase y)] at b
  have t : ((X.erase x).card : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr (card_le_univ _)
  have u : (Y.card:ℝ) ≤ Fintype.card V := Nat.cast_le.mpr (card_le_univ _)
  linarith only [a,b,t,u]

end Erdos917.Avoiding
