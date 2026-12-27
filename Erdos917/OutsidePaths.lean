import Erdos917.OutsideEdges

/-!
# Counting closed walks of length four in a rectangle
-/

namespace Erdos917.Avoiding
open Finset SimpleGraph EdgeRows Rooted
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {X Y : Finset V}

noncomputable def common (G : SimpleGraph V) (Y : Finset V) (a x : V) : ℝ :=
  ∑ y ∈ Y, hit G a y * hit G x y

noncomputable def walks (G : SimpleGraph V) (X Y : Finset V) : ℝ :=
  ∑ a ∈ X, ∑ x ∈ X, common G Y a x ^ 2

theorem common_total (G : SimpleGraph V) (X Y : Finset V) :
    (∑ a ∈ X, ∑ x ∈ X, common G Y a x) = ∑ y ∈ Y, deg G X y ^ 2 := by
  have first (a : V) :
      (∑ x ∈ X, common G Y a x) = ∑ y ∈ Y, hit G a y*deg G X y := by
    unfold common
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_sum,← hit_sum]
    exact congrArg (hit G a y * ·) (sum_congr rfl fun _ _ => hit_symm _ _ _)
  simp_rw [first]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_mul,sq]
  have eq : ∑ a ∈ X, hit G a y = deg G X y := by
    rw [← hit_sum]
    exact sum_congr rfl fun _ _ => hit_symm _ _ _
  rw [eq]

theorem neighbors_count (G : SimpleGraph V) (X Y : Finset V) (a b : V) :
    count (within G X b) (within G Y a) G.Adj =
      ∑ x ∈ X, hit G x b * common G Y a x := by
  simp only [count,within,sum_filter,common]
  refine sum_congr rfl fun x _ => ?_
  rw [hit_symm G x b]
  by_cases yes : G.Adj b x
  · simp only [hit,if_pos yes,one_mul]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> norm_num
  simp [hit,yes]

theorem walks_at (G : SimpleGraph V) (X Y : Finset V) (a : V) :
    (∑ x ∈ X, common G Y a x ^ 2) =
      ∑ b ∈ Y, hit G a b * count (within G X b) (within G Y a) G.Adj := by
  simp_rw [neighbors_count,mul_sum]
  rw [sum_comm (s:=Y)]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [← mul_assoc]
  rw [← sum_mul,sq]
  rfl

theorem walks_bound {u : ℝ}
    (bound : ∀ a ∈ X, ∀ b ∈ Y, G.Adj a b →
      count (within G X b) (within G Y a) G.Adj ≤ u) :
    walks G X Y ≤ count X Y G.Adj*u := by
  unfold walks count
  simp_rw [walks_at,sum_mul]
  refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
  unfold hit
  split
  · next e => simpa only [one_mul] using bound a ha b hb e
  simp

end Erdos917.Avoiding
