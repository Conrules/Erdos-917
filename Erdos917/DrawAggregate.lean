import Erdos917.DrawConflicts
import Erdos917.DrawEnergy

/-!
# The finite two-stage sampling inequality
-/

namespace Erdos917.Draw
open Finset SimpleGraph
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I] {N : V → Finset V}
  {R : V → V → Finset V} {k : ℝ} {m C : ℝ}


/-- Any common-row sample admits at most m simultaneously successful selections. -/
def Capacity (N : V → Finset V) (R : V → V → Finset V) (I : Type*) [Fintype I]
    (m : ℝ) : Prop :=
  ∀ f : I → V, ∀ b, ((chosen (core N f) (tests N R f) b).card:ℝ) ≤ m

theorem combine {t L d e J K T w : ℝ} (ct : 0 < C) (ht : 0 < t) (hm : 0 < m)
    (hl : 0 ≤ L) (ha : d ≤ t*(k*J)) (hb : e ≤ t^2*(k^2*K))
    (main : C*t^2*T ≤ 16*C*t^2*(w*m^2) + 16*t*m*d + 8*C*L*m*e) :
    C*T ≤ 16*C*m^2*w + 16*m*k*J + 8*C*L*m*k^2*K := by
  apply le_of_mul_le_mul_left _ (show 0 < t^2 by positivity)
  linarith only [main,mul_le_mul_of_nonneg_left ha (show 0 ≤ 16*t*m by positivity),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ 8*C*L*m by positivity)]

noncomputable def moment (N : V → Finset V) (j : ℕ) : ℝ := ∑ z, co N z^j

theorem aggregate_aux (I : Type*) [Fintype I] (c : 0 < C) (pos : 0 < m) (time : 4*Real.exp (4*C) ≤ (Fintype.card I))
    (off : ∀ x, R x x = ∅) (size : ∀ x z, ((R x z).card:ℝ) ≤ k)
    (small : Capacity N R I m) :
    C*moment N (Fintype.card I) ≤ 16*C*m^2*(Fintype.card V:ℝ)^(Fintype.card I) +
      16*m*k*moment N ((Fintype.card I)-1) + 8*C*Real.exp (4*C)*m*k^2*moment N ((Fintype.card I)-2) := by
  have ht := lt_of_lt_of_le (show 0 < 4*Real.exp (4*C) by positivity) time
  have out (f : I → V) (x : V) (_ : x ∈ core N f) (i : I) :
      x ∉ tests N R f x i := by simp [tests,off]
  have all := sum_le_sum (s := univ) fun f _ =>
    menu c pos time (tests N R f) (small f) (out f)
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_fun,Nat.cast_pow] at all
  rw [energy I N] at all
  exact combine c ht pos (Real.exp_pos _).le (degree_estimate I N size)
    (repeat_estimate I N size) all

theorem aggregate {t : ℕ} (c : 0 < C) (pos : 0 < m) (time : 4*Real.exp (4*C) ≤ t)
    (off : ∀ x, R x x = ∅) (size : ∀ x z, ((R x z).card:ℝ) ≤ k)
    (small : Capacity N R (Fin t) m) :
    C*moment N t ≤ 16*C*m^2*(Fintype.card V:ℝ)^t +
      16*m*k*moment N (t-1) + 8*C*Real.exp (4*C)*m*k^2*moment N (t-2) := by
  simpa using aggregate_aux (Fin t) c pos (by simpa using time) off size small

end Erdos917.Draw
