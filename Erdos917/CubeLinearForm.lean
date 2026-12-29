import Erdos917.CubeToggle

/-!
# Pairing the contributions of a coordinate to an even moment
-/

namespace Erdos917.TraceFit.Cube
open Finset
open scoped Classical

variable {D : Type*} [Fintype D] {k : ℕ} {f : ℕ → ℚ}


noncomputable def form (w : D → ℚ) (s : Finset D) := ∑ i, w i * basis i s

theorem switch_form (w : D → ℚ) (i : D) (s : Finset D) :
    form w s - form w (switch i s) = 2*w i*basis i s := by
  unfold form
  rw [← sum_sub_distrib,sum_eq_single i]
  · rw [switch_basis,if_pos rfl]
    ring
  · intro j _ ne
    rw [switch_basis,if_neg ne,sub_self]
  simp

theorem pair_change (w : D → ℚ) (n : ℕ) (i : D) (s : Finset D) :
    w i*basis i s*(form w s)^(2*n+1) +
        w i*basis i (switch i s)*(form w (switch i s))^(2*n+1) ≤
      2*(w i)^2*(2*(n:ℚ)+1)*(((form w s)^2)^n + ((form w (switch i s))^2)^n) := by
  have ha : |basis i s| = 1 := by unfold basis; split <;> norm_num
  have h := odd_change (form w s) (form w (switch i s)) n
  rw [switch_form,abs_mul,ha,abs_mul,abs_of_pos (by norm_num : (0:ℚ)<2)] at h
  rw [switch_basis,if_pos rfl,mul_neg,neg_mul,← sub_eq_add_neg,← mul_sub]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul,ha,mul_one]
  apply (mul_le_mul_of_nonneg_left h (abs_nonneg (w i))).trans
  rw [mul_one,← mul_assoc,← mul_assoc,show |w i| *(2*|w i|)=2*(w i)^2 by
    rw [mul_left_comm,← sq,sq_abs]]

theorem coord_moment (w : D → ℚ) (n : ℕ) (i : D) :
    (∑ s : Finset D, w i*basis i s*(form w s)^(2*n+1)) ≤
      2*(w i)^2*(2*(n:ℚ)+1)*(∑ s : Finset D, ((form w s)^2)^n) := by
  let u (s : Finset D) := w i*basis i s*(form w s)^(2*n+1)
  let v (s : Finset D) := ((form w s)^2)^n
  let e := (switch_twice i).toPerm
  have h := sum_le_sum (s := (univ : Finset (Finset D))) (fun s _ => pair_change w n i s)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,
    show ∑ s, u (switch i s) = ∑ s, u s from Equiv.sum_comp e u,
    show ∑ s, v (switch i s) = ∑ s, v s from Equiv.sum_comp e v] at h
  unfold u v at h
  linarith only [h]

end Erdos917.TraceFit.Cube
