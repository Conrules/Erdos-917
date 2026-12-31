import Erdos917.PinCount

/-!
# A finite averaging argument for choosing several representatives
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} [Fintype X]
  {N : Y → Finset X} {Q : J → Finset Y} {U : Finset X}
  {a : X → ℝ} {t r : ℕ} {k : ℝ}

/-- A probability distribution on the rows of one left witness. -/
structure Law (U : Finset X) (a : X → ℝ) : Prop where
  pos : ∀ x, 0 ≤ a x
  norm : ∑ x, a x = 1
  inside : ∀ x, 0 < a x → x ∈ U

noncomputable def meanAt (a f : X → ℝ) := ∑ x, a x * f x

theorem Law.le_mean (p : Law U a) (f : X → ℝ) :
    ∃ x ∈ U, f x ≤ meanAt a f := by
  obtain ⟨z,hz⟩ : ∃ x, 0 < a x := by
    by_contra! bad
    have h := sum_nonpos (s := univ) (fun x _ => bad x)
    rw [p.norm] at h
    norm_num at h
  by_contra! h
  have lt : (∑ x, a x * meanAt a f) < ∑ x, a x * f x := by
    refine sum_lt_sum ?_ ⟨z,mem_univ _,mul_lt_mul_of_pos_left (h z (p.inside z hz)) hz⟩
    intro x _
    rcases (p.pos x).eq_or_lt with e|e
    · simp [← e]
    · exact mul_le_mul_of_nonneg_left (h x (p.inside x e)).le e.le
  rw [← sum_mul,p.norm,one_mul] at lt
  exact lt_irrefl _ lt

theorem meanAt_add (a f g : X → ℝ) :
    meanAt a (fun x => f x + g x) = meanAt a f + meanAt a g := by
  simp only [meanAt,mul_add,sum_add_distrib]

theorem meanAt_mul (a f : X → ℝ) (c : ℝ) :
    meanAt a (fun x => c * f x) = c * meanAt a f := by
  simp only [meanAt,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

noncomputable def outsideMass (N : Y → Finset X) (a : X → ℝ) (y : Y) :=
  ∑ x, if x ∈ N y then 0 else a x

noncomputable def remaining (N : Y → Finset X) (a : X → ℝ) (t : ℕ) (S : Finset Y) :=
  ∑ y ∈ S, outsideMass N a y ^ t

theorem miss_step (N : Y → Finset X) (a : X → ℝ) (t : ℕ) (S : Finset Y) :
    meanAt a (fun x => remaining N a t (S.filter fun y => x ∉ N y)) =
      remaining N a (t+1) S := by
  unfold meanAt remaining
  simp only [sum_filter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  have e : outsideMass N a y ^ (t+1) =
      ∑ x, (if x ∈ N y then 0 else a x) * outsideMass N a y ^ t := by
    rw [← sum_mul,pow_succ',outsideMass]
  rw [e]
  apply sum_congr rfl
  intro x _
  by_cases h : x ∈ N y <;> simp [h]


end Erdos917.ColumnElim
