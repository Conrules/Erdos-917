import Erdos917.VariationSupport

/-!
# Writing retained column triangles as directed circuits
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] {D F : Finset (V × V)} {x y z u : V} {r k L m E : ℝ}
open Selector (link trim)
variable {A N : V → Finset V} {R : V → V → Finset V}

def columnArcs (A : V → Finset V) (R : V → V → Finset V) (u : V) : Finset (V × V) :=
  univ.filter fun e => e.2 ∈ books A R u e.1

theorem arc_mem : (x,y) ∈ columnArcs A R u ↔ y ≠ x ∧ y ∈ link A R u x := by
  simp [columnArcs,books]

theorem column_returns (sym : ∀ x z, R x z = R z x) (A : V → Finset V) (u x y : V) :
    returns (columnArcs A R u) x y = pages A R u x y := by
  ext z
  have eq : x ∈ link A R u z ↔ z ∈ link A R u x :=
    ⟨Selector.link_sym sym,Selector.link_sym sym⟩
  simp only [returns,mem_filter,mem_univ,true_and,arc_mem,eq,pages,mem_sdiff,
    mem_inter,mem_insert,mem_singleton,ne_eq,eq_comm (a:=x) (b:=z)]
  tauto

theorem column_circuits (sym : ∀ x z, R x z = R z x) (A : V → Finset V) (u : V) :
    circuits (columnArcs A R u) = genuine A R u := by
  rw [circuit_eq]
  conv_lhs =>
    arg 1
    unfold columnArcs
  rw [sum_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp only [column_returns sym]
  conv_rhs =>
    arg 1
    rw [show books A R u x = univ.filter (fun y => y ∈ books A R u x) by ext; simp]
  rw [sum_filter]

theorem arc_card (A : V → Finset V) (R : V → V → Finset V) (u : V) :
    ((columnArcs A R u).card:ℝ) = ∑ x, ((books A R u x).card:ℝ) := by
  unfold columnArcs
  rw [← sum_boole,Fintype.sum_prod_type]
  simp

theorem arcs_small (hL : 1 ≤ L) (hk : 1 ≤ k) (N : V → Finset V)
    (R : V → V → Finset V) (u : V) :
    ((columnArcs (trim N R L k) R u).card:ℝ) ≤ 2*L*k*Fintype.card V := by
  rw [arc_card]
  have e (x : V) : ((books (trim N R L k) R u x).card:ℝ) ≤ 2*L*k :=
    (Nat.cast_le.mpr (card_le_card (erase_subset _ _))).trans (Selector.link_bound N R hL hk u x)
  exact (sum_le_sum (s:=univ) fun x _ => e x).trans_eq (by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_comm])

theorem circuits_small (hL : 1 ≤ L) (hk : 1 ≤ k)
    (sub : D ⊆ columnArcs (trim N R L k) R u) :
    circuits D ≤ 2*L*k*D.card := by
  apply circuits_le
  intro x y _
  refine le_trans ?_ (Selector.link_bound N R hL hk u y)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z hz
  exact (arc_mem.mp (sub (mem_filter.mp hz).2.1)).2

end

end Erdos917.Variation
