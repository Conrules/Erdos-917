import Erdos917.CubeSign

/-!
# Second moment of level sizes on the Boolean cube
-/

namespace Erdos917.TraceFit.Cube
open Finset
open scoped Classical

variable {D : Type*} [Fintype D] {k : ℕ} {f : ℕ → ℚ}

noncomputable def basis (i : D) (s : Finset D) : ℚ :=
  if i ∈ s then -1 else 1

theorem sum_basis (s : Finset D) :
    ∑ i : D, basis i s = (Fintype.card D:ℚ) - 2*s.card := by
  have eq (i : D) : basis i s = 1 - 2*(if i ∈ s then 1 else 0) := by
    unfold basis
    split <;> norm_num
  simp only [eq,sum_sub_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
    univ_inter,sum_const,card_univ,nsmul_eq_mul,mul_one]

theorem basis_sq (i j : D) :
    ∑ s : Finset D, basis i s * basis j s =
      if i = j then (2:ℚ)^Fintype.card D else 0 := by
  by_cases eq : i = j
  · have sq (s : Finset D) : basis j s * basis j s = 1 := by
      unfold basis
      split <;> norm_num
    simp [eq,sq,Fintype.card_finset]
  rw [if_neg eq]
  let u (k : D) := if k = i then (-1:ℚ) else 1
  let v (k : D) := if k = j then (-1:ℚ) else 1
  have to_char (s : Finset D) : basis i s * basis j s =
      char (fun k => u k * v k) s := by
    unfold char
    rw [prod_mul_distrib]
    exact congrArg₂ (· * ·) (prod_ite_eq' s i (fun _ => (-1:ℚ))).symm
      (prod_ite_eq' s j (fun _ => (-1:ℚ))).symm
  simp_rw [to_char]
  exact orthogonal (card_pos.mpr ⟨i,by simp [negs,u,v,eq]⟩)

theorem moment (D : Type*) [Fintype D] :
    ∑ s : Finset D, ((Fintype.card D:ℚ) - 2*s.card)^2 =
      Fintype.card D*(2:ℚ)^Fintype.card D := by
  have sq (s : Finset D) :
      ((Fintype.card D:ℚ) - 2*s.card)^2 =
      ∑ i : D, ∑ j : D, basis i s * basis j s := by
    rw [← sum_basis s,pow_two,sum_mul]
    simp_rw [mul_sum]
  simp_rw [sq]
  rw [sum_comm]
  have each (i : D) :
      ∑ s : Finset D, ∑ j : D, basis i s * basis j s = (2:ℚ)^Fintype.card D := by
    rw [sum_comm]
    simp [basis_sq]
  simp [each]


end Erdos917.TraceFit.Cube
