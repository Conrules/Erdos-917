import Erdos917.ProfileRootProduct

/-!
# Paying for close points through the degrees of their neighbors
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

variable {q m d ρ ξ κ η b p F G X J N L R C Z D K t u v w : ℝ}

theorem close_missing (high : q+m ≤ ρ+d) (low : d ≤ q+ξ) : m ≤ ρ+ξ := by
  linarith

theorem close_ratio (high : q+m ≤ ρ+d) (low : d ≤ q+ξ)
    (small : ρ ≤ q) (pos : 0 ≤ ρ+ξ) :
    m*(q+ξ) ≤ (ρ+ξ)*d := by
  have a := mul_le_mul_of_nonneg_right (close_missing high low) (sub_nonneg.mpr small)
  have c := mul_le_mul_of_nonneg_left high pos
  linarith only [a,c]

theorem close_regularized (high : q+m ≤ ρ+d) (low : d ≤ q+ξ)
    (small : ρ < q) (pos : 0 ≤ ρ+ξ) (pq : 0 < q+ξ)
    (pm : 0 ≤ m) (pe : 0 < η) :
    1 ≤ ((ρ+ξ)/(q+ξ) + η/(q-ρ)) * (d/(m+η)) := by
  have a : m ≤ (ρ+ξ)/(q+ξ)*d := by
    rw [div_mul_eq_mul_div,le_div_iff₀ pq]
    exact close_ratio high low small.le pos
  have c : η ≤ η/(q-ρ)*d := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr small)]
    exact mul_le_mul_of_nonneg_left (by linarith only [high,pm]) pe.le
  rw [←mul_div_assoc,le_div_iff₀ (add_pos_of_nonneg_of_pos pm pe),one_mul,add_mul]
  exact add_le_add a c

theorem short_list_payment (pn : 0 ≤ N) (pr : 0 ≤ R)
    (pq : 0 ≤ q) (pc : 0 ≤ C)
    (lists : J ≤ N+L) (close : L ≤ Z*(p+R)) (room : ρ*N+κ*R ≤ D-X)
    (a : q ≤ C*ρ) (b : q*Z ≤ C*κ) :
    q*J ≤ C*(D-X)+q*Z*p := by
  have h := mul_le_mul_of_nonneg_left (lists.trans (add_le_add le_rfl close)) pq
  linarith only [h,mul_le_mul_of_nonneg_right a pn,mul_le_mul_of_nonneg_right b pr,
    mul_le_mul_of_nonneg_left room pc]

theorem short_list_product (px : 0 ≤ X) (pn : 0 ≤ N) (pr : 0 ≤ R)
    (pq : 0 ≤ q) (pc : 0 ≤ C)
    (lists : J ≤ N+L) (close : L ≤ Z*(p+R)) (room : ρ*N+κ*R ≤ D-X)
    (a : q ≤ C*ρ) (b : q*Z ≤ C*κ)
    (prod : t*K^2 ≤ q*X*(J+K)) :
    t*K^2 ≤ X*(C*(D-X)+q*Z*p+q*K) := by
  have h := short_list_payment pn pr pq pc lists close room a b
  linarith only [prod,mul_le_mul_of_nonneg_left h px]

end Erdos917.Profile
