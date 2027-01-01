import Erdos917.VariationBookArcs
import Erdos917.VariationMany

/-!
# A supported set of conflict arcs in every crowded column
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V] {D F : Finset (V × V)} {x y z u : V} {r k L m E : ℝ}
open Selector (link trim trim_sub mem_link)
variable {A N : V → Finset V} {R : V → V → Finset V}

structure Supported (N : V → Finset V) (R : V → V → Finset V)
    (u : V) (L k E : ℝ) (D : Finset (V × V)) : Prop where
  sub : D ⊆ columnArcs (trim N R L k) R u
  many : 2*(Fintype.card V:ℝ)*k < E*D.card
  rich : ∀ x y, (x,y) ∈ D → k ≤ E*(returns D x y).card

theorem Supported.arc (h : Supported N R u L k E D) (e : (x,y) ∈ D) :
    x ≠ y ∧ u ∈ N x ∧ u ∈ N y ∧ u ∈ R x y := by
  obtain ⟨ne,link⟩ := arc_mem.mp (h.sub e)
  obtain ⟨a,b,c⟩ := mem_link.mp link
  exact ⟨Ne.symm ne,trim_sub a,trim_sub b,c.resolve_left (Ne.symm ne)⟩

theorem Supported.nonempty (h : Supported N R u L k E D) (kp : 0 < k) : D.Nonempty := by
  apply nonempty_iff_ne_empty.mpr
  intro eq
  have b := h.many
  rw [eq,card_empty,Nat.cast_zero,mul_zero] at b
  exact (by positivity : 0 ≤ 2*(Fintype.card V:ℝ)*k).not_gt b

theorem supports (hL : 1 ≤ L) (hk : 1 ≤ k) (sym : ∀ x z, R x z = R z x)
    (hit : u ∈ crowded N R L m k) :
    ∃ D, Supported N R u L k (stage L m k (Fintype.card V)) D := by
  let E := stage L m k (Fintype.card V)
  let T := columnArcs (trim N R L k) R u
  have ep : 0 < E := stage_pos _ _ _ _
  have lp := zero_lt_one.trans_le hL
  have kp := zero_lt_one.trans_le hk
  have b : 10*L*Fintype.card V*k^2 < E*circuits T := by
    unfold T
    rw [column_circuits sym]
    exact (mem_filter.mp hit).2
  obtain ⟨D,sub,best,rich⟩ := select_arcs T k ep.le
  refine ⟨D,sub,?_,rich⟩
  have ub : (T.card:ℝ) ≤ 2*L*k*Fintype.card V := arcs_small hL hk _ _ _
  have c := circuits_small hL hk sub
  unfold profit at best
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*L*k)
  change _ < _ * (E*D.card)
  linarith only [best,b,mul_le_mul_of_nonneg_left ub kp.le,mul_le_mul_of_nonneg_left c ep.le,
    (show 0 ≤ k*(D.card:ℝ) by positivity)]

end

end Erdos917.Variation
