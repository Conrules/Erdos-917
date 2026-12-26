import Erdos917.Deviation

/-!
# Polynomial certificates for the endpoint penalties

Use a free interval for the shifted missing degree. Outside it
charge a penalty linear in the distance to the interval. The
inside arc count is used only through its two elementary bounds.
-/

namespace Erdos917
open SimpleGraph Finset

variable {N c z : ℝ}

noncomputable def costDistance (N c : ℝ) : ℝ :=
  max 0 (max (0.317*N - c) (c - 0.3415*N))

private theorem lower_piece (h : 0 ≤ N) (hc : c ≤ N) :
    1/2 * (N-c)*N*c*(0.317*N-c) ≤ (32/75*N^2-0.04*N*c)*(3*c-N)^2 := by
  linarith only [sq_nonneg (N*(c-0.319*N)+0.00105981*N^2),
    sq_nonneg (N^2),sq_nonneg (N*(c-0.319*N)),
    mul_nonneg (mul_nonneg h (sub_nonneg.mpr hc)) (sq_nonneg (c-0.319*N))]

private theorem upper_piece (h : 0 ≤ N) (hc : 0 ≤ c) :
    1/2 * (N-c)*N*c*(c-0.3415*N) ≤ (32/75*N^2-0.04*N*c)*(3*c-N)^2 := by
  linarith only [sq_nonneg (N*(c-0.349*N)+0.00078146*N^2),
    sq_nonneg (N^2),sq_nonneg (N*(c-0.349*N)),
    mul_nonneg (mul_nonneg h hc) (sq_nonneg (c-0.349*N))]

private theorem full_piece (N c : ℝ) :
    (2*(1.25*N-c)*c-0.64*N^2)*c^2 + 1/2 * (N-c)*N*c*(c-0.3415*N) ≤
      (32/75*N^2-0.04*N*c)*(3*c-N)^2 := by
  linarith only [sq_nonneg (N*(c-0.37*N)+0.0015835*N^2),sq_nonneg (N^2),
    sq_nonneg (N*(c-0.37*N)),sq_nonneg ((c-0.37*N)*(c-0.22*N))]

theorem distance_budget (p : 0 < c) (hc : c ≤ N) (lo : 0 ≤ z) (hi : z ≤ c^2) :
    (2*(1.25*N-c)*c-0.64*N^2)*z + 1/2*(N-c)*N*c*costDistance N c ≤
      (32/75*N^2-0.04*N*c)*(3*c-N)^2 := by
  have h := (p.trans_le hc).le
  rcases le_total (2*(1.25*N-c)*c-0.64*N^2) 0 with neg | pos
  · refine le_trans (add_le_add_left (mul_nonpos_of_nonpos_of_nonneg neg lo) _) ?_
    rw [zero_add]
    let f := 1/2*(N-c)*N*c
    have fpos : 0 ≤ f :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hc)) h) p.le
    rw [costDistance,mul_max_of_nonneg _ _ fpos,mul_max_of_nonneg _ _ fpos,mul_zero]
    have diff : 0 ≤ 32/75 * N^2 - 0.04*N*c := by
      linarith only [sq_nonneg N,mul_le_mul_of_nonneg_left hc h]
    exact max_le (mul_nonneg diff (sq_nonneg _)) (max_le (lower_piece h hc) (upper_piece h p.le))
  have high : 0.3415*N ≤ c := by
    apply le_of_mul_le_mul_left _ (p.trans_le hc)
    linarith only [pos,sq_nonneg (c-0.3415*N),sq_nonneg N]
  have eq : costDistance N c = c-0.3415*N := by
    unfold costDistance
    rw [max_eq_right (by linarith : 0.317*N-c ≤ c-0.3415*N),max_eq_right (by linarith)]
  rw [eq]
  exact (add_le_add_left (mul_le_mul_of_nonneg_left hi pos) _).trans (full_piece N c)

/-- Allow the constants at the two endpoints to be charged to the
deviation and reciprocal terms. -/
theorem distance_bound (p : 0 < c) (hc : c ≤ N) (lo : 0 ≤ z) (hi : z ≤ c^2) :
    2*(1.25*N-c)*z + 2*(N-c)*(N/4*costDistance N c) +
        0.04*N*(c*((3*c-N)^2/c)) ≤
      0.64*N^2*(z*(1/c)) + 32/75*N^2*((3*c-N)^2/c) := by
  field_simp
  linarith only [distance_budget p hc lo hi]

end Erdos917
