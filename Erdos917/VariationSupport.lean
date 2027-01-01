import Erdos917.VariationCircuits

/-!
# A large set of arcs with many returns at every arc
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] {D F : Finset (V × V)} {x y z u : V} {r k L m E : ℝ}

def profit (E k : ℝ) (D : Finset (V × V)) : ℝ := E*circuits D-3*k*D.card

theorem optimal_returns (ep : 0 ≤ E) (opt : ∀ F ⊆ D, profit E k F ≤ profit E k D)
    (e : (x,y) ∈ D) :
    k ≤ E*(returns D x y).card := by
  have h := opt (D.erase (x,y)) (erase_subset _ _)
  have n : ((D.erase (x,y)).card:ℝ)+1 = D.card := by
    exact_mod_cast card_erase_add_one e
  unfold profit at h
  linarith only [h,congrArg (fun z : ℝ => k*z) n,
    mul_le_mul_of_nonneg_left (erase_circuits e) ep]

theorem select_arcs (D : Finset (V × V)) (k : ℝ) (ep : 0 ≤ E) :
    ∃ F ⊆ D, profit E k D ≤ profit E k F ∧
      ∀ x y, (x,y) ∈ F → k ≤ E*(returns F x y).card := by
  obtain ⟨F,sub,opt⟩ := exists_max_image D.powerset (profit E k)
    ⟨D,mem_powerset.mpr (Subset.refl _)⟩
  have l := mem_powerset.mp sub
  refine ⟨F,l,opt D (mem_powerset.mpr (Subset.refl _)),?_⟩
  intro x y h
  exact optimal_returns ep (fun s hs => opt s (mem_powerset.mpr (hs.trans l))) h

theorem circuit_eq (D : Finset (V × V)) :
    circuits D = ∑ e ∈ D, ((returns D e.1 e.2).card:ℝ) := by
  conv_rhs =>
    arg 1
    rw [show D = univ.filter (fun e => e ∈ D) by ext; simp]
  rw [sum_filter,Fintype.sum_prod_type]
  simp only [circuits,set_circuit]

theorem circuits_le (deg : ∀ x y, (x,y) ∈ D → ((returns D x y).card:ℝ) ≤ r) :
    circuits D ≤ r*D.card := by
  rw [circuit_eq]
  refine (sum_le_sum (s:=D) fun e he => deg e.1 e.2 he).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]

end

end Erdos917.Variation
