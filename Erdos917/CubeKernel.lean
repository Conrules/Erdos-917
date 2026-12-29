import Erdos917.CubeLevels

/-!
# Rows supported on a label and the ball about its opposite
-/

namespace Erdos917.TraceFit.Cube
open Finset
open scoped Classical

variable {D : Type*} [Fintype D] {k : ℕ} {f : ℕ → ℚ}

def Signs (u : D → ℚ) : Prop := ∀ j, u j = 1 ∨ u j = -1

def Away (k : ℕ) (u v : D → ℚ) : Prop :=
  0 < (negs fun i => u i*v i).card ∧ k < (negs fun i => -u i*v i).card

noncomputable def row (f : ℕ → ℚ) (u : D → ℚ) (s : Finset D) : ℚ :=
  char u s - f s.card * char (fun i => -u i) s

omit [Fintype D] in
theorem omitted {A : Finset ℕ} (h : ∀ n ∈ A, f n = (-1:ℚ)^n)
    (u : D → ℚ) {s : Finset D} (hs : s.card ∈ A) : row f u s = 0 := by
  unfold row
  rw [opposite,h _ hs,← mul_assoc,← mul_pow]
  simp

theorem expand_row {A : Finset ℕ} (h : ∀ n ∈ A, f n = (-1:ℚ)^n) (u v : D → ℚ) :
    ∑ s ∈ tail D A, row f u s * char v s =
    (∑ s : Finset D, char (fun i => u i*v i) s) -
      ∑ s : Finset D, f s.card * char (fun i => -u i*v i) s := by
  unfold tail
  rw [sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  have all : row f u s * char v s =
      char (fun i => u i*v i) s - f s.card * char (fun i => -u i*v i) s := by
    simp only [row,char,prod_mul_distrib,sub_mul,mul_assoc]
  rw [← all]
  by_cases hs : s.card ∈ A
  · simp [hs,omitted h _ hs]
  simp [hs]

theorem off {A : Finset ℕ} (h : ∀ n ∈ A, f n = (-1:ℚ)^n)
    (hf : Vanishes D k f) {u v : D → ℚ} (ha : Away k u v) :
    ∑ s ∈ tail D A, row f u s * char v s = 0 := by
  rw [expand_row h,orthogonal ha.1,hf _ ha.2,sub_zero]

theorem diagonal {A : Finset ℕ} (h : ∀ n ∈ A, f n = (-1:ℚ)^n)
    (hf : Vanishes D k f) (hk : k < Fintype.card D) {u : D → ℚ} (hu : Signs u) :
    ∑ s ∈ tail D A, row f u s * char u s = (2:ℚ)^Fintype.card D := by
  have sq (i : D) : u i*u i = 1 := by rcases hu i with e|e <;> simp [e]
  have opp : negs (fun i => -u i*u i) = univ := by simp [negs,neg_mul,sq]
  rw [expand_row h,hf _ (by rw [opp,card_univ]; exact hk),sub_zero]
  simp [sq,char,Fintype.card_finset]


end Erdos917.TraceFit.Cube
