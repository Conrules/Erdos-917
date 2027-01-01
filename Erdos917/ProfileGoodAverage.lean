import Erdos917.ProfileRestoreCount

/-!
# A common lower bound on the restored mass and its unused allowance
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d α μ : ℕ} {q θ β δ E τ η : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}
  {Ω : ℝ} {κ ν : ℕ}
  {D H X₁ Y₁ : Finset V} {i j : Fin 5} {M m l t g : ℝ}
  {T : Finset (V × V)} {K : Finset V} {ω : V × V → ℝ} {ϕ : V → ℝ}
  {Z : V → Finset V} {L₀ : V → Prop}
  {ρ : ℝ}

theorem retained_mass {a g h M N q H : ℝ}
    (pos : 0 ≤ h) (small : h < q) (nn : 0 ≤ N)
    (charged : (a-g)*(q-h)+N ≤ M) (cap : M ≤ (a-H)*(q-h)) :
    H ≤ g ∧ H*q+N ≤ g*q := by
  have u : N ≤ (g-H)*(q-h) := by linarith only [charged,cap]
  have good : H ≤ g := by
    by_contra! bad
    exact not_lt_of_ge (nn.trans u)
      (mul_neg_of_neg_of_pos (sub_neg.mpr bad) (sub_pos.mpr small))
  exact ⟨good,by linarith only [u,mul_nonneg (sub_nonneg.mpr good) pos]⟩

theorem restored_allowance (G : SimpleGraph V) (A B C P Q : Finset V) (q H : ℝ)
    (small : (Q.card:ℝ) < A.card*q)
    (cap : vacancies G A C ≤ (A.card-H)*(A.card*q-Q.card)) :
    let W := restored G A B C P Q q
    H ≤ W.card ∧ H*(A.card*q)+vacancies G W C ≤ W.card*(A.card*q) := by
  let W := restored G A B C P Q q
  have nn : 0 ≤ vacancies G W C := by
    rw [vacancies_hits]
    exact sum_nonneg fun x _ => sub_nonneg.mpr (hits_le G C x)
  exact retained_mass (Nat.cast_nonneg Q.card) small nn (restored_cost G A B C P Q q).2 cap

end Erdos917.Profile
