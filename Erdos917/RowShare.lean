import Erdos917.SavedSet

/-!
# Split a product estimate without replacing the factors by fixed tangents
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical


/-- Use a single maximizer for all the estimates with the same price and budget. -/
structure RowShare (T B n x : ℝ) : Prop where
  non : 0 ≤ x
  cap : x ≤ n
  paid : T*x ≤ B
  full : x = n ∨ 0 < T ∧ B ≤ T*x

variable {T U H n p q s D W R : ℝ}

theorem rowShare_exists (pos : 0 ≤ U) (size : 0 ≤ n) (T : ℝ) :
    ∃ x, RowShare T U n x := by
  by_cases full : T*n ≤ U
  · exact ⟨n,size,le_rfl,full,Or.inl rfl⟩
  have pt : 0 < T := by
    by_contra! le
    exact full ((mul_nonpos_of_nonpos_of_nonneg le size).trans pos)
  have pay : T*(U/T) = U := mul_div_cancel₀ U pt.ne'
  exact ⟨U/T,div_nonneg pos pt.le,
    (div_le_iff₀ pt).mpr (by linarith only [not_le.mp full]),pay.le,Or.inr ⟨pt,pay.ge⟩⟩

theorem RowShare.split_cost (left : RowShare T U n p) (right : RowShare T H s q)
    (sd : 0 ≤ D) (ss : 0 ≤ s) (dn : D ≤ n) (dw : D ≤ W)
    (cap : R ≤ s*D) (price : T*R ≤ s*U+W*H) : R ≤ s*p+W*q := by
  have nw := sd.trans dw
  rcases left.full with eq|⟨pos,up⟩
  · exact cap.trans ((mul_le_mul_of_nonneg_left (dn.trans_eq eq.symm) ss).trans
      (le_add_of_nonneg_right (mul_nonneg nw right.non)))
  rcases right.full with eq|⟨_,lim⟩
  · rw [eq,mul_comm W]
    exact cap.trans ((mul_le_mul_of_nonneg_left dw ss).trans
      (le_add_of_nonneg_left (mul_nonneg ss left.non)))
  apply le_of_mul_le_mul_left _ pos
  linarith only [price,mul_le_mul_of_nonneg_left up ss,mul_le_mul_of_nonneg_left lim nw]

theorem RowShare.self_cost (r : RowShare T H s q)
    (ss : 0 ≤ s) (cap : R ≤ s*s) (price : T*R ≤ 2*s*H) :
    R ≤ 2*s*q := by
  rcases r.full with eq|⟨pos,up⟩
  · rw [eq]
    linarith only [cap,sq_nonneg s]
  apply le_of_mul_le_mul_left _ pos
  linarith only [price,mul_le_mul_of_nonneg_left up ss]

end Erdos917
