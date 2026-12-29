import Erdos917.TravelDual

/-!
# A uniform bound for all short signed sums over the successive frames
-/

namespace Erdos917.TraceFit.Travel
open Finset SimpleGraph
open scoped Classical

open Cube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Type*} [Fintype D] {L t : ℕ} {h : ℝ}


variable {g : ℕ → D → E} {r : ℝ}

def Bound (g : ℕ → D → E) (t L : ℕ) (h r : ℝ) : Prop :=
  0 ≤ h ∧ ∀ φ : StrongDual ℝ E, ‖φ‖ ≤ 1 →
    (∑ i ∈ range t, cost (g i) φ L h) ≤ r

theorem of_powers (g : ℕ → D → E) (n : ℕ) (hp : 0 < h)
    (limit : ∀ φ : StrongDual ℝ E, ‖φ‖ ≤ 1 →
      2*((t:ℝ)*L*h^(n+1) + ∑ i ∈ range t, ∑ j, |φ (g i j)|^(n+1)) ≤ r*h^n) :
    Bound g t L h r := by
  refine ⟨hp.le,fun φ hφ => ?_⟩
  apply le_of_mul_le_mul_right _ (pow_pos hp n)
  apply le_trans _ (limit φ hφ)
  simp only [cost,← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  have hs : (∑ i ∈ range t, ∑ j, max (|φ (g i j)|-h) 0)*h^n ≤
      ∑ i ∈ range t, ∑ j, |φ (g i j)|^(n+1) := by
    simp only [sum_mul]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => charge_power _ hp _
  rw [mul_assoc (2:ℝ),add_mul,pow_succ]
  exact mul_le_mul_of_nonneg_left (add_le_add (le_of_eq (by ring)) hs) (by norm_num)

theorem Bound.norm (a : Bound g t L h r) {u : E}
    (e : ∀ φ : StrongDual ℝ E, φ u ≤ ∑ i ∈ range t, cost (g i) φ L h) : ‖u‖ ≤ r := by
  obtain ⟨φ,hle,he⟩ := exists_dual_vector'' ℝ u
  have eq : φ u = ‖u‖ := by simpa using he
  exact eq.symm.le.trans ((e φ).trans (a.2 φ hle))

end Erdos917.TraceFit.Travel
