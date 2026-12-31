import Erdos917.ProfileTrace

/-!
# Charging exceptions at the centers to the original deletion colorings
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

structure Palette (G : SimpleGraph V) (A B C : Finset V) (r : ℕ)
    (seen : B → Prop) (M : B → Finset A) (F : B → A → V → Fin 5) : Prop where
  sub : ∀ b, M b ⊆ adjCols G A B b
  view : ∀ b, seen b → ∀ a ∈ M b, View G A B C r a.val b.val (F b a)

noncomputable def errors (G : SimpleGraph V) (C : Finset V) (seen : B → Prop)
    (F : B → A → V → Fin 5) (b : B) (a : A) : Finset C :=
  if seen b then (near G C b.val).filter (fun z => F b a z.val ≠ 2) else ∅

noncomputable def keep (G : SimpleGraph V) (seen : B → Prop)
    (F : B → A → V → Fin 5) (M : B → Finset A) (z : C) (b : B) : Finset A :=
  (M b).filter fun a => z ∉ errors G C seen F b a

theorem count_keep (G : SimpleGraph V) (seen : B → Prop)
    (F : B → A → V → Fin 5) (M : B → Finset A) (z : C) (b : B) :
    ((M b).card:ℝ) - (keep G seen F M z b).card =
      ∑ a ∈ M b, if z ∈ errors G C seen F b a then (1:ℝ) else 0 := by
  let P := fun a => z ∈ errors G C seen F b a
  have h := card_filter_add_card_filter_not (s := M b) P
  have eq : (((M b).filter P).card:ℝ) + (keep G seen F M z b).card = (M b).card := by
    exact_mod_cast h
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact sub_eq_of_eq_add eq.symm

theorem Palette.column_loss (p : Palette G A B C r seen M F) (b : B) :
    (∑ z : C, (((M b).card:ℝ)-(keep G seen F M z b).card)) ≤ (A.card:ℝ)*r := by
  simp only [count_keep]
  rw [sum_comm]
  have one (a : A) (ha : a ∈ M b) :
      (∑ z : C, if z ∈ errors G C seen F b a then (1:ℝ) else 0) ≤ r := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
    by_cases ok : seen b
    · simp only [errors,if_pos ok]
      exact_mod_cast (p.view b ok a ha).third
    · simp [errors,ok]
  have h := sum_le_sum one
  rw [sum_const,nsmul_eq_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg r))
  exact_mod_cast (card_le_univ (M b)).trans (Fintype.card_coe A).le

end Erdos917.Profile
