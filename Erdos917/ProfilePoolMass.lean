import Erdos917.ProfileFringe

/-!
# Size bounds for the two unions of exceptional sets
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

theorem two_pools {p z : ℝ}
    (pn : 0 ≤ p) (zn : 0 ≤ z) (gp : 0 < g) (ln : 0 ≤ l) (lo : 2*l < t)
    (init : p*(t-l) ≤ l*g)
    (step : p*(t-l)+z*(g-p) ≤ l*g)
    (pair : p*(t-z)+z*(g-p) ≤ l*g) :
    z ≤ l ∧ p*t ≤ l*g := by
  have pg : p < g := by
    by_contra! no
    linarith only [init,mul_lt_mul_of_pos_right lo (gp.trans_le no),
      mul_nonneg (sub_nonneg.mpr no) ln]
  have zl : z ≤ l := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr pg)
    linarith only [step,mul_le_mul_of_nonneg_left lo.le pn]
  have ge : 2*p ≤ g := by
    by_contra! no
    have tt : 0 < t-2*z := by linarith only [zl,lo]
    linarith only [pair,mul_lt_mul_of_pos_right no tt,mul_lt_mul_of_pos_right lo gp]
  exact ⟨zl,by linarith only [pair,mul_nonneg zn (sub_nonneg.mpr ge)]⟩

theorem vacancies_nonneg (G : SimpleGraph V) (B C : Finset V) :
    0 ≤ vacancies G B C := by
  rw [vacancies_hits]
  exact sum_nonneg fun u _ => sub_nonneg.mpr (hits_le G C u)

theorem Parts.gap_pos (s : Parts G A B C O q θ r) : 0 < A.card*(1-θ) :=
  mul_pos s.pos (by linarith only [s.q0,s.far])

theorem Parts.limit_exists (s : Parts G A B C O q θ r)
    (few : 2*vacancies G B C < (A.card*(1-θ))*(A.card*θ)) :
    ∃ l : ℝ, 0 ≤ l ∧ 2*l < A.card*θ ∧ vacancies G B C = l*(A.card*(1-θ)) := by
  let g := A.card*(1-θ)
  have e : 0 < g := s.gap_pos
  have eq := div_mul_cancel₀ (vacancies G B C) e.ne'
  refine ⟨_,div_nonneg (vacancies_nonneg G B C) e.le,?_,eq.symm⟩
  apply lt_of_mul_lt_mul_right _ e.le
  change 2*(vacancies G B C/g)*g < A.card*θ*g
  rw [mul_assoc,eq,mul_comm (A.card*θ)]
  exact few

theorem Fringe.mass (e : Fringe G B C (A.card*q) l P Q)
    (s : Parts G A B C O q θ r)
    (pos : 0 ≤ l) (low : 2*l < A.card*θ) (eq : vacancies G B C = l*(A.card*(1-θ))) :
    (Q.card:ℝ) ≤ l ∧ P.card*(A.card*θ) ≤ vacancies G B C := by
  rw [eq]
  have a := e.seed.cost.trans (vacancies_mono e.left)
  have b := sparse_seed e.left e.right e.seed e.toB
  have c := sparse_cross e.left e.right e.toC e.toB
  rw [s.other,eq] at a
  rw [s.other,s.side,eq] at b c
  apply two_pools (Nat.cast_nonneg _) (Nat.cast_nonneg _) s.gap_pos pos low
  · linarith only [a]
  · linarith only [b]
  · linarith only [c]

theorem Fringe.bounds (e : Fringe G B C (A.card*q) l P Q)
    (s : Parts G A B C O q θ r) :
    P.card*(A.card*θ-(Q.card:ℝ))+Q.card*(A.card*(1-θ)-(P.card:ℝ)) ≤ vacancies G B C := by
  have a := sparse_cross e.left e.right e.toC e.toB
  rw [s.side,s.other] at a
  linarith only [a]

end Erdos917.Profile
