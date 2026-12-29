import Erdos917.CubeMetric
import Erdos917.CubeCenters

/-!
# A row supported in a Hamming ball and detecting any point of it
-/

namespace Erdos917.TraceFit.Cube
open Finset
open scoped Classical

variable {D : Type*} [Fintype D] {k : ℕ} {f : ℕ → ℚ}

noncomputable def weight (f : ℕ → ℚ) (u : D → ℚ) (s : Finset D) :=
  f s.card * char u s

theorem weighted {A : Finset ℕ} (h : ∀ n ∈ A, f n = 0) (u v : D → ℚ) :
    ∑ s ∈ tail D A, weight f u s * char v s =
      ∑ s : Finset D, f s.card * char (fun i => u i*v i) s := by
  unfold tail
  rw [sum_filter]
  apply sum_congr rfl
  intro s _
  by_cases hs : s.card ∈ A
  · simp [hs,h _ hs]
  simp only [hs,not_false_eq_true,if_true,weight,char,prod_mul_distrib,mul_assoc]

omit [Fintype D] in
theorem both {u v : D → ℚ} (hu : Signs u) (hv : Signs v) :
    Signs fun i => u i*v i := by
  intro i
  rcases hu i with e|e <;> rcases hv i with f|f <;> norm_num [e,f]

theorem supported {A : Finset ℕ} {u v : D → ℚ} {L : ℕ}
    (hu : Signs u) (hv : Signs v) (hd : A.card ≤ Fintype.card D)
    (hl : 2*A.card ≤ L) (hx : dist u v ≤ L) :
    ∃ a : Finset D → ℚ, (∑ s ∈ tail D A, a s * char v s) ≠ 0 ∧
      ∀ z : D → ℚ, Signs z → (∑ s ∈ tail D A, a s * char z s) ≠ 0 → dist u z ≤ L := by
  obtain ⟨w,hw,e,le⟩ := move hu hv hd hl hx
  obtain ⟨f,h,hits⟩ := sharp D A
  refine ⟨weight f w,?_,?_⟩
  · rw [weighted hits]
    exact (h.2 _ (both hw hv) ((distance hw hv).trans e)).ne'
  intro z hz ne
  rw [weighted hits] at ne
  have b : dist w z ≤ A.card := by
    by_contra! bad
    exact ne (h.1 _ (by rwa [distance hw hz]))
  exact (triangle u w z).trans ((Nat.add_le_add_left b _).trans le)

theorem center_row {A : Finset ℕ} {v : D → ℚ}
    (hv : Signs v) (hd : A.card < Fintype.card D) :
    ∃ a : Finset D → ℚ, (∑ s ∈ tail D A, a s * char v s) ≠ 0 ∧
      ∀ z : D → ℚ, Signs z → (∑ s ∈ tail D A, a s * char z s) ≠ 0 →
        v = z ∨ dist (fun i => -v i) z ≤ A.card := by
  obtain ⟨f,h,hit⟩ := interpolate (A:=A) (D:=D) (fun n => (-1:ℚ)^n)
  refine ⟨row f v,?_,?_⟩
  · rw [diagonal hit h hd hv]
    positivity
  intro z hz hn
  refine or_iff_not_imp_left.mpr fun ne => le_of_not_gt fun gt => hn (off hit h ⟨?_,?_⟩)
  · rw [distance hv hz]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have opp : Signs (fun i => -v i) := by
    intro i
    rcases hv i with e|e <;> norm_num [e]
  rwa [distance opp hz]


end Erdos917.TraceFit.Cube
