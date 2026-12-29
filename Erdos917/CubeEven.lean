import Erdos917.CubeLinearForm

/-!
# Higher moments for a rational linear form in independent signs
-/

namespace Erdos917.TraceFit.Cube
open Finset
open scoped Classical

variable {D : Type*} [Fintype D] {k : ℕ} {f : ℕ → ℚ}


theorem raise_moment (w : D → ℚ) (n : ℕ) :
    (∑ s : Finset D, ((form w s)^2)^(n+1)) ≤
      (2*(∑ i, (w i)^2)*(2*(n:ℚ)+1))*(∑ s : Finset D, ((form w s)^2)^n) := by
  have eq (s : Finset D) :
      ((form w s)^2)^(n+1) = ∑ i, w i*basis i s*(form w s)^(2*n+1) := by
    rw [← sum_mul,← pow_mul,show 2*(n+1) = 2*n+1+1 by omega,pow_succ']
    rfl
  simp_rw [eq]
  rw [sum_comm]
  apply (sum_le_sum (s:=univ) (fun i _ => coord_moment w n i)).trans
  rw [← sum_mul,← sum_mul,← mul_sum]

theorem even_moment (w : D → ℚ) (n : ℕ) :
    (∑ s : Finset D, ((form w s)^2)^n) ≤
      (4*n*(∑ i, (w i)^2))^n * (2:ℚ)^Fintype.card D := by
  induction n with
  | zero => simp [Fintype.card_finset]
  | succ m ih =>
    have e := sum_nonneg (s := (univ : Finset D)) (fun i _ => sq_nonneg (w i))
    have a : 2*(∑ i, (w i)^2)*(2*(m:ℚ)+1) ≤ 4*(↑(m+1):ℚ)*(∑ i, (w i)^2) := by
      push_cast
      linarith only [e]
    apply (raise_moment w m).trans
    conv_rhs => rw [pow_succ' _ m,mul_assoc]
    refine mul_le_mul a (ih.trans ?_) (by positivity) (by positivity)
    have a' : 4*(m:ℚ)*(∑ i, (w i)^2) ≤ 4*(↑(m+1):ℚ)*(∑ i, (w i)^2) := by
      push_cast
      linarith only [e]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) a' _) (by positivity)

theorem all_moments (D : Type*) [Fintype D] (n : ℕ) :
    (∑ s : Finset D, (((Fintype.card D:ℚ)-2*s.card)^2)^n) ≤
      (4*n*(Fintype.card D:ℚ))^n * (2:ℚ)^Fintype.card D := by
  simpa [form,sum_basis] using even_moment (fun _ : D => (1:ℚ)) n

theorem tail_power (D : Type*) [Fintype D] (n L : ℕ) :
    (tail D (band (Fintype.card D) L)).card * (L^2)^n ≤
      (4*n*Fintype.card D)^n * 2^Fintype.card D := by
  let S := tail D (band (Fintype.card D) L)
  have b : (S.card:ℚ)*(L^2)^n ≤
      (4*n*(Fintype.card D:ℚ))^n * (2:ℚ)^Fintype.card D := by
    calc
      _ = ∑ _ ∈ S, ((L:ℚ)^2)^n := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ s ∈ S, (((Fintype.card D:ℚ)-2*s.card)^2)^n :=
        sum_le_sum fun _ h => pow_le_pow_left₀ (by positivity) (gap h) _
      _ ≤ ∑ s : Finset D, (((Fintype.card D:ℚ)-2*s.card)^2)^n :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
      _ ≤ _ := all_moments D n
  exact_mod_cast b

end Erdos917.TraceFit.Cube
