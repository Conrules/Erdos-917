import Erdos917.ProfileParts

/-!
# Counting the edges of the core incident with the first part
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph ColumnElim

variable {V : Type*} {G : SimpleGraph V} {A B C O : Finset V} {x y : V}
  {f : V → Fin 5} {r μ g : ℕ}
  {seen large : B → Prop} {b : B} {a : A}
  {E : B → Prop} {R : Finset V} {M : B → Finset A}
  {F : B → A → V → Fin 5}
  {a₀ q θ β w : ℝ}

theorem near_reverse (G : SimpleGraph V) (A B : Finset V) :
    (∑ b : B, ((near G A b.val).card:ℝ)) = ∑ a : A, ((near G B a.val).card:ℝ) := by
  simp only [near,card_filter,Nat.cast_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  by_cases h : G.Adj a.val b.val
  · simp [h,h.symm]
  · have k : ¬G.Adj b.val a.val := fun e => h e.symm
    simp [h,k]

theorem Parts.many (p : Parts G A B C O q β r) :
    (A.card:ℝ)^2*(1+q) ≤
      (∑ b : B, ((adjCols G A B b).card:ℝ)) + ∑ c : C, ((adjCols G A C c).card:ℝ) := by
  unfold adjCols
  rw [near_reverse,near_reverse G A C,← sum_add_distrib]
  have one (a : A) : A.card*(1+q) ≤
      ((near G B a.val).card:ℝ)+(near G C a.val).card :=
    (le_add_of_nonneg_right (Nat.cast_nonneg r)).trans (p.rows a).le
  have k := sum_le_sum (s := univ) fun a _ => one a
  rwa [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,← mul_assoc,← sq] at k

end Erdos917.Profile
