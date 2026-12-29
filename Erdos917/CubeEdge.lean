import Erdos917.CubeKernel
import Erdos917.CubeMoment

/-!
# Positive outer coefficient for a polynomial killing prescribed levels
-/

namespace Erdos917.TraceFit.Cube
open Finset
open scoped Classical

variable {D : Type*} [Fintype D] {k : ℕ} {f : ℕ → ℚ}

def Sharp (D : Type*) [Fintype D] (k : ℕ) (f : ℕ → ℚ) : Prop :=
  Vanishes D k f ∧ ∀ u : D → ℚ, Signs u → (negs u).card = k →
    0 < ∑ s : Finset D, f s.card * char u s

theorem sharp_base (D : Type*) [Fintype D] : Sharp D 0 (fun _ => 1) := by
  refine ⟨constant _ _,?_⟩
  intro u hu h
  have all (j : D) : u j = 1 := by
    refine (hu j).resolve_right fun hj => ?_
    have p : 0 < (negs u).card := card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    omega
  simp [char,all]

omit [Fintype D] in
theorem flip_signs {u : D → ℚ} (hu : Signs u) (j : D) : Signs (changeSign u j) := by
  intro i
  by_cases eq : i = j
  · rcases hu i with e|e <;> simp [changeSign,if_pos eq,e]
  simpa [changeSign,eq] using hu i

theorem at_negative {u : D → ℚ} {j : D} (hj : j ∈ negs u) :
    negs (changeSign u j) = (negs u).erase j := by
  ext i
  by_cases eq : i = j
  · subst i
    norm_num [negs,changeSign,(mem_filter.mp hj).2]
  simp [negs,changeSign,eq]

theorem step_formula (u : D → ℚ) (a : ℕ) (f : ℕ → ℚ) :
    (∑ s : Finset D, (2*((a:ℚ)-s.card)*f s.card)*char u s) =
    (∑ i : D, ∑ s : Finset D, f s.card * char (changeSign u i) s) -
      ((Fintype.card D:ℚ)-2*a)*(∑ s : Finset D, f s.card*char u s) := by
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun (i:D) (s:Finset D) =>
    f s.card * char (changeSign u i) s),mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  have he (i : D) : char (changeSign u i) s = char u s * basis i s :=
    flip_char u i s
  simp only [he,← mul_sum,sum_basis]
  ring


end Erdos917.TraceFit.Cube
