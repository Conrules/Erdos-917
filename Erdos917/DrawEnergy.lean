import Erdos917.DrawColumns
import Erdos917.DrawMoments

/-!
# Common-neighborhood moments obtained by double counting
-/

namespace Erdos917.Draw
open Finset SimpleGraph
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I] {N : V → Finset V}
  {R : V → V → Finset V} {k : ℝ}


theorem pair_total (z : V × V) (N : V → Finset V) :
    co N z = ∑ y, if y ∈ N z.1 ∧ y ∈ N z.2 then (1:ℝ) else 0 := by
  rw [sum_boole]
  unfold co
  congr 2
  ext
  simp

theorem square_core (N : V → Finset V) (R : V → V → Finset V) (f : I → V) :
    ((core N f).card:ℝ)^2 = costs N R ∅ f := by
  have eq : univ.filter (fun z => Meets N R ∅ z f) = core N f ×ˢ core N f := by
    ext z
    simp [Meets]
  rw [costs,sum_boole,eq,card_product,Nat.cast_mul,sq]

theorem energy (I : Type*) [Fintype I] (N : V → Finset V) :
    ∑ f : I → V, ((core N f).card:ℝ)^2 = ∑ z, co N z ^ Fintype.card I := by
  let R : V → V → Finset V := fun _ _ => ∅
  simp_rw [square_core N R,costs]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [through]
  simp

noncomputable def length (N : V → Finset V) : ℝ := ∑ x, ((N x).card:ℝ)

theorem column_totals (N : V → Finset V) :
    ∑ z, co N z = ∑ y, ((univ.filter fun x => y ∈ N x).card:ℝ)^2 := by
  simp_rw [fun z => pair_total z N]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  let S := univ.filter fun x => y ∈ N x
  have h : univ.filter (fun z : V × V => y ∈ N z.1 ∧ y ∈ N z.2) = S ×ˢ S := by
    ext
    simp [S]
  rw [sum_boole,h,card_product,Nat.cast_mul,sq]

theorem column_sum (N : V → Finset V) :
    ∑ y, ((univ.filter fun x => y ∈ N x).card:ℝ) = length N := by
  simp_rw [← sum_boole]
  rw [sum_comm]
  simp [length]

theorem initial {d : ℝ} (hd : 0 ≤ d)
    (size : d*(Fintype.card V:ℝ)^2 ≤ length N) :
    ((univ : Finset (V × V)).card:ℝ)*(d^2*(Fintype.card V:ℝ)) ≤ ∑ z, co N z := by
  let n := (Fintype.card V:ℝ)
  let c (y : V) := ((univ.filter fun x => y ∈ N x).card:ℝ)
  have one (y : V) (_ : y ∈ univ) : 2*(d*n)*c y ≤ (d*n)^2 + c y ^ 2 := by
    linarith only [sq_nonneg (c y-d*n)]
  have h := sum_le_sum one
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ] at h
  unfold c at h
  rw [column_sum,← column_totals] at h
  rw [card_univ,Fintype.card_prod,Nat.cast_mul]
  unfold n at h
  linarith only [h,mul_le_mul_of_nonneg_left size
    (show 0 ≤ d*(Fintype.card V:ℝ) by positivity)]

end Erdos917.Draw
