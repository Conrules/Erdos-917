import Erdos917.ColorRows

/-!
# Dimension bound with a distinguished color at each vertex

The distinguished row h(u) carries zero mass. We also omit one more row
at each vertex, and record the sum of the input coefficients just once.
A private nonzero entry for each index then forces injectivity.
-/

namespace Erdos917.Propagation
open Finset Module
open scoped Classical

variable {V C T : Type*} [Fintype V] [Fintype C] [Fintype T]

noncomputable def observations (S : V → Finset C) (f : T → V → C) (p : T → V → ℚ) :
    (T → ℚ) →ₗ[ℚ] (Option (Σ u, ↥(S u)) → ℚ) where
  toFun a
    | none => ∑ j, a j
    | some ⟨u,c⟩ => row f p a u c
  map_add' a b := by
    funext w
    cases w <;> simp [row,add_mul,sum_add_distrib]
  map_smul' s a := by
    funext w
    cases w <;> simp [row,mul_assoc,mul_sum]

theorem row_bound (D : V → V → C → Prop) (r : V)
    (f : T → V → C) (p : T → V → ℚ) (b : V → C) (S : V → Finset C)
    (sol : ∀ j, Solution (fun u v => D u v (f j u)) r (p j))
    (small : ∀ j u, p j u ≠ 0 → f j u ≠ b u → f j u ∈ S u)
    (mark : ∀ j, ∃ u, p j u ≠ 0 ∧ ∀ i, f i u = f j u → i = j) :
    Fintype.card T ≤ 1 + ∑ u, (S u).card := by
  have inj : Function.Injective (observations S f p) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro a ha
    have input : ∑ j, a j = 0 := congrFun ha none
    have h : ∀ u c, c ≠ b u → row f p a u c = 0 := by
      intro u c ne
      by_cases hc : c ∈ S u
      · exact congrFun ha (some ⟨u,c,hc⟩)
      apply sum_eq_zero
      intro j hj
      have eq := (mem_filter.mp hj).2
      have zp : p j u = 0 := by
        by_contra nz
        subst c
        exact hc (small j u nz ne)
      rw [zp,mul_zero]
    funext j
    obtain ⟨u,hp,only⟩ := mark j
    have v := all_zero D r sol input h u (f j u)
    unfold row at v
    rw [sum_eq_single j] at v
    · exact (mul_eq_zero.mp v).resolve_right hp
    · exact fun i hi hij => (hij (only i (mem_filter.mp hi).2)).elim
    · simp
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_pi,finrank_pi,Fintype.card_option,Fintype.card_sigma,add_comm] at bound
  simpa only [Fintype.card_coe] using bound


omit [Fintype C] in
private theorem choose_row (L : Finset C) (c : C) (hc : c ∈ L) :
    ∃ b : C, ∃ S : Finset C, S.card = L.card - 2 ∧
      ∀ z ∈ L, z ≠ c → z ≠ b → z ∈ S := by
  have card := card_erase_of_mem hc
  by_cases h : (L.erase c).Nonempty
  · obtain ⟨b,hb⟩ := h
    refine ⟨b,(L.erase c).erase b,?_,?_⟩
    · rw [card_erase_of_mem hb,card]; omega
    · exact fun z hz nc nb => mem_erase.mpr ⟨nb,mem_erase.mpr ⟨nc,hz⟩⟩
  have empty := not_nonempty_iff_eq_empty.mp h
  rw [empty,card_empty] at card
  exact ⟨c,∅,by rw [card_empty]; omega,fun z hz nc _ =>
    (h ⟨z,mem_erase.mpr ⟨nc,hz⟩⟩).elim⟩

theorem capacity (D : V → V → C → Prop) (r : V)
    (f : T → V → C) (p : T → V → ℚ) (h : V → C) (L : V → Finset C)
    (sol : ∀ j, Solution (fun u v => D u v (f j u)) r (p j))
    (base : ∀ u, h u ∈ L u) (mem : ∀ j u, f j u ∈ L u)
    (diff : ∀ j u, 0 < p j u → f j u ≠ h u)
    (mark : ∀ j, ∃ u, 0 < p j u ∧ ∀ i, f i u = f j u → i = j) :
    Fintype.card T ≤ 1 + ∑ u, ((L u).card - 2) := by
  choose b S size cover using fun u => choose_row (L u) (h u) (base u)
  simp_rw [← size]
  refine row_bound D r f p b S sol (fun j u nz nb => ?_) (fun j => ?_)
  · exact cover u _ (mem j u) (diff j u (lt_of_le_of_ne ((sol j).nonneg u) (Ne.symm nz))) nb
  · obtain ⟨u,hu,uniq⟩ := mark j
    exact ⟨u,hu.ne',uniq⟩

end Erdos917.Propagation
