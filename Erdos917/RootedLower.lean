import Erdos917.RootedTriangles

/-!
# A lower bound for the number of ordered triangles from the average degree
-/

namespace Erdos917.Rooted
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} [Fintype V] {F : SimpleGraph V} {r : ℝ}

theorem degree_pair (F : SimpleGraph V) (x y : V) :
    ((outNbr F x).card : ℝ)+(outNbr F y).card ≤ Fintype.card V+(link F x y).card := by
  have eq : link F x y = outNbr F x ∩ outNbr F y := by ext; simp
  have id := card_union_add_card_inter (outNbr F x) (outNbr F y)
  have le := card_le_univ (outNbr F x ∪ outNbr F y)
  exact_mod_cast (show (outNbr F x).card + (outNbr F y).card ≤
    Fintype.card V+(link F x y).card by rw [eq]; omega)

theorem triangle_lower (F : SimpleGraph V) :
    2*(∑ x, ((outNbr F x).card : ℝ)^2) ≤
      (arcs F).card*(Fintype.card V : ℝ)+triangleSum F (fun _ _ _ => 1) := by
  have b := sum_le_sum (s:=univ) fun x _ =>
    sum_le_sum (s:=outNbr F x) fun y _ => degree_pair F x y
  simp only [sum_add_distrib] at b
  have rev : (∑ x, ∑ y ∈ outNbr F x, ((outNbr F y).card : ℝ)) =
      ∑ x, ∑ _y ∈ outNbr F x, ((outNbr F x).card : ℝ) :=
    sum_reverse (R:=F.Adj) (fun _ _ e => e.symm) (fun _ y => (outNbr F y).card)
  rw [rev,← two_mul] at b
  simp only [sum_const,nsmul_eq_mul,← sum_mul] at b
  simpa only [triangleSum,sum_const,nsmul_eq_mul,mul_one,arcs_count,Nat.cast_sum,sq] using b

theorem average_square (hr : 0 ≤ r) (h : r*Fintype.card V ≤ (arcs F).card) :
    r*(arcs F).card ≤ ∑ x, ((outNbr F x).card : ℝ)^2 := by
  have one (x : V) (_ : x ∈ univ) :
      2*r*((outNbr F x).card : ℝ) ≤ ((outNbr F x).card : ℝ)^2+r^2 := by
    linarith only [sq_nonneg (((outNbr F x).card : ℝ)-r)]
  have all := sum_le_sum one
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← Nat.cast_sum,← arcs_count] at all
  linarith only [all,mul_le_mul_of_nonneg_left h hr]

theorem average_triangles (hr : 0 ≤ r) (h : r*Fintype.card V ≤ (arcs F).card) :
    (2*r-Fintype.card V)*(arcs F).card ≤ triangleSum F (fun _ _ _ => 1) := by
  linarith only [average_square hr h,triangle_lower F]

end Erdos917.Rooted
