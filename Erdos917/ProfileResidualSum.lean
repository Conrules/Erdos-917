import Erdos917.ProfileResidualRatio

/-!
# Summing the remaining payments over the short list
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

variable {q m d ρ ξ κ η b p F G X J N L R C Z D K t u v w i j x y E H α β γ θ : ℝ}

variable {ι : Type*} {S : Finset ι} {cost gap degree : ι → ℝ}

theorem residual_rows (pq : 0 < q) (pr : 0 < ρ) (small : ρ < q)
    (px : 0 ≤ ξ) (pe : 0 < η)
    (zero : ∀ i ∈ S, 0 ≤ cost i) (less : ∀ i ∈ S, cost i ≤ ρ)
    (pm : ∀ i ∈ S, 0 ≤ gap i)
    (high : ∀ i ∈ S, q+gap i ≤ cost i+degree i)
    (low : ∀ i ∈ S, degree i ≤ q+ξ) :
    (S.card:ℝ) - (∑ i ∈ S, cost i)/ρ ≤
      (residualRatio q ρ ξ + η/(q-ρ)) * ∑ i ∈ S, degree i/(gap i+η) := by
  have h := sum_le_sum (s := S) (fun i hi =>
    residual_regular pq pr small px (zero i hi) (less i hi) (pm i hi) pe
      (high i hi) (low i hi))
  simpa only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,div_eq_mul_inv,← sum_mul,← mul_sum] using h

theorem residual_budget (pq : 0 ≤ q) (pr : 0 < ρ) (pc : 0 ≤ C)
    (pn : 0 ≤ N) (pe : 0 ≤ E) (pz : 0 ≤ Z)
    (lists : J ≤ N+L) (close : L-E/ρ ≤ H*Z)
    (room : ρ*N+E+Z ≤ D-X)
    (a : q ≤ C*ρ) (b : q*H ≤ C) :
    q*J ≤ C*(D-X) := by
  have h : q/ρ ≤ C := (div_le_iff₀ pr).mpr a
  have h' : q*(E/ρ) ≤ C*E := by
    rw [← mul_div_assoc,← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right h pe
  linarith only [mul_le_mul_of_nonneg_left lists pq,mul_le_mul_of_nonneg_left close pq,
    h',mul_le_mul_of_nonneg_right a pn,mul_le_mul_of_nonneg_right b pz,
    mul_le_mul_of_nonneg_left room pc]

theorem residual_test (pq : 0 ≤ q) (pr : 0 < ρ) (pc : 0 ≤ C)
    (pn : 0 ≤ N) (pe : 0 ≤ E) (pz : 0 ≤ Z) (px : 0 ≤ X)
    (lists : J ≤ N+L) (close : L-E/ρ ≤ H*Z)
    (room : ρ*N+E+Z ≤ D-X)
    (a : q ≤ C*ρ) (b : q*H ≤ C)
    (prod : t*K^2 ≤ q*X*(J+K)) :
    t*K^2 ≤ X*(C*(D-X)+q*K) := by
  have v := residual_budget pq pr pc pn pe pz lists close room a b
  linarith only [prod,mul_le_mul_of_nonneg_left v px]

end Erdos917.Profile
