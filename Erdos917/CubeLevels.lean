import Erdos917.CubeSign

/-!
# Interpolating prescribed signs on a set of frequency levels
-/

namespace Erdos917.TraceFit.Cube
open Finset
open scoped Classical

variable {D : Type*} [Fintype D] {k : ℕ} {f : ℕ → ℚ}

theorem add_degree (hf : Vanishes D k f) :
    Vanishes D (k+1) (fun n => (n:ℚ) * f n) := by
  intro u h
  have each (s : Finset D) :
      (s.card:ℚ) * f s.card * char u s =
        ∑ j : D, if j ∈ s then f s.card * char u s else 0 := by
    rw [← sum_filter]
    simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_assoc]
  simp_rw [each]
  rw [sum_comm]
  exact sum_eq_zero fun j _ => one_coordinate hf h j

theorem interpolate {A : Finset ℕ} (g : ℕ → ℚ) :
    ∃ f : ℕ → ℚ, Vanishes D A.card f ∧ ∀ n ∈ A, f n = g n := by
  induction A using Finset.induction_on generalizing g with
  | empty => exact ⟨fun _ => 0,constant _ _,by simp⟩
  | @insert a S ha ih =>
    let v (n : ℕ) := (g n-g a)/((n:ℚ)-a)
    obtain ⟨p,hp,hits⟩ := ih v
    refine ⟨fun n => g a + (n:ℚ)*p n - (a:ℚ)*p n,?_,?_⟩
    · rw [card_insert_of_notMem ha]
      intro u h
      simp only [sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]
      have z := constant (D:=D) (g a) (S.card+1) u h
      have t := add_degree hp u h
      have w := hp u (by omega)
      simp only [mul_assoc] at t ⊢
      rw [z,t,← mul_sum,w]
      ring
    · intro n hn
      rcases mem_insert.mp hn with rfl | mem
      · ring
      have ne : n ≠ a := fun eq => ha (eq ▸ mem)
      have diff : (n:ℚ)-a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne)
      dsimp only
      rw [hits n mem]
      unfold v
      field_simp
      ring

noncomputable def tail (D : Type*) [Fintype D] (A : Finset ℕ) : Finset (Finset D) :=
  univ.filter fun s => s.card ∉ A

omit [Fintype D] in
theorem opposite (u : D → ℚ) (s : Finset D) :
    char (fun j => -u j) s = (-1:ℚ)^s.card * char u s := by
  have eq (i : D) : -u i = (-1:ℚ)*u i := by ring
  simp only [char,eq,prod_mul_distrib,prod_const]

end Erdos917.TraceFit.Cube
