import Erdos917.FitDecode

/-!
# Evaluate a linear combination after combining the occurrences of a vertex
-/

namespace Erdos917.TraceFit
open Finset SimpleGraph Submodule Module
open scoped Classical

variable {V C R : Type*} [Fintype C] [Fintype R] {G : SimpleGraph V}
  {X : Finset V} {P : V → V → Prop} {k t : ℕ}
  {z : C → V} {U : R → C → ℚ} {x p : V} {c : C}

noncomputable def combine (k : ℕ) (z : C → V) (U : R → C → ℚ) :
    R → V × Fin k → ℚ :=
  fun r q => ∑ b ∈ univ.filter (fun b => z b = q.1), U r b * tag b ^ q.2.val

theorem combined_value (a : R → ℚ) (x : V) (j : Fin k) :
    value (combine k z U) a (x,j) =
      ∑ b ∈ univ.filter (fun b => z b = x), value U a b * tag b ^ j.val := by
  simp only [value,combine,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem Readable.evaluation (h : Readable G X z U p x c) (hx : x ∈ X) (k : ℕ) :
    ∃ a : R → ℚ, (∀ j : Fin k, value (combine k z U) a (x,j) = tag c ^ j.val) ∧
      ∀ y ∈ X, ¬G.Adj p y → ∀ j : Fin k, value (combine k z U) a (y,j) = 0 := by
  obtain ⟨eq,a,unit,off⟩ := h
  refine ⟨a,fun j => ?_,fun y hy ny j => ?_⟩
  · rw [combined_value,sum_eq_single_of_mem c (mem_filter.mpr ⟨mem_univ _,eq⟩),unit,one_mul]
    intro b hb ne
    have bx := (mem_filter.mp hb).2
    have zero : value U a b = 0 := by
      by_contra nz
      exact ne ((off b (bx.symm ▸ hx) nz).2 bx)
    rw [zero,zero_mul]
  rw [combined_value]
  apply sum_eq_zero
  intro b hb
  have by' := (mem_filter.mp hb).2
  have zero : value U a b = 0 := by
    by_contra nz
    exact ny (by rw [← by']; exact (off b (by'.symm ▸ hy) nz).1)
  rw [zero,zero_mul]

theorem value_combination {S A : Type*} [Fintype S] (M : R → A → ℚ)
    (b : S → ℚ) (a : S → R → ℚ) (w : A) :
    value M (fun r => ∑ i, b i * a i r) w =
      ∑ i, b i * value M (a i) w := by
  simp only [value,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

end Erdos917.TraceFit
