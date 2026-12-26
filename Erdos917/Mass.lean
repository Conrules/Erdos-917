import Erdos917.ArcCount
import Erdos917.LocalCost

/-!
# Reciprocal mass and nonneighbor mass

All weights in this file use a common nonnegative shift. The
one-point erasure theorem supplies shift two on a narrow subgraph.
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] (F : SimpleGraph V) (k : ℝ)

noncomputable def cost (x : V) : ℝ := lack F x + k
noncomputable def recipWeight (x : V) : ℝ := 1 / cost F k x
noncomputable def mass : ℝ := ∑ x, recipWeight F k x
noncomputable def nonMass (x : V) : ℝ := ∑ y ∈ univ.filter (fun y => ¬F.Adj x y), recipWeight F k y
noncomputable def totalCost : ℝ := ∑ x, cost F k x

/-- A condition solely on the graph and the shift. -/
def ReciprocalLinks : Prop :=
  ∀ a b, F.Adj a b → (∑ x ∈ univ.filter (fun x => x ∈ common F a b), recipWeight F k x) ≤ 1

theorem totalCost_eq :
    totalCost F k = (Fintype.card V : ℝ) * (Fintype.card V + k) - (arcs F).card := by
  unfold totalCost cost
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  linarith only [lack_total F]

variable {k}

theorem cost_pos (hk : 0 ≤ k) (x : V) : 0 < cost F k x :=
  add_pos_of_pos_of_nonneg (by exact_mod_cast lack_pos F x) hk

theorem totalCost_nonneg (hk : 0 ≤ k) : 0 ≤ totalCost F k :=
  sum_nonneg fun x _ => (cost_pos F hk x).le

theorem mass_lower (hk : 0 ≤ k) :
    (Fintype.card V : ℝ)^2 ≤ totalCost F k * mass F k :=
  full_ratio_sum (cost F k) (cost_pos F hk)

/-- Reversing the nonedges gives a second ratio inequality. -/
theorem nonMass_lower (hk : 0 ≤ k) :
    (Fintype.card V : ℝ)^2 - (arcs F).card ≤ ∑ x, cost F k x * nonMass F k x := by
  rw [← lack_total F,add_sub_cancel_right]
  exact ratio_sum (R := fun x y => ¬F.Adj x y)
    (fun _ _ h e => h e.symm) (cost F k) (cost_pos F hk)

/-- Total nonneighbor mass counts each vertex once per nonneighbor. -/
theorem nonMass_total (hk : 0 ≤ k) :
    (∑ x, nonMass F k x) = Fintype.card V - k * mass F k := by
  have each (x : V) :
      (lack F x : ℝ) * recipWeight F k x = 1 - k * recipWeight F k x := by
    have p := cost_pos F hk x
    have h : cost F k x * recipWeight F k x = 1 := by
      unfold recipWeight
      field_simp
    unfold cost at h
    linarith only [h]
  unfold nonMass
  rw [sum_reverse (R := fun x y => ¬F.Adj x y)
    (fun _ _ h e => h e.symm) (fun _ y => recipWeight F k y)]
  simp only [sum_const,nsmul_eq_mul]
  change (∑ x, (lack F x : ℝ) * recipWeight F k x) = _
  simp_rw [each]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,card_univ,← mul_sum]
  rfl

variable {F}

/-- For an edge, every vertex is a common neighbor or a nonneighbor
of at least one endpoint. -/
theorem ReciprocalLinks.edge (h : ReciprocalLinks F k) (hk : 0 ≤ k)
    {x y : V} (e : F.Adj x y) :
    mass F k - 1 ≤ nonMass F k x + nonMass F k y := by
  have p : mass F k ≤ (∑ z ∈ univ.filter (fun z => z ∈ common F x y), recipWeight F k z) +
      (nonMass F k x + nonMass F k y) := by
    unfold mass nonMass
    simp only [sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro z _
    have non : 0 ≤ recipWeight F k z := (one_div_pos.mpr (cost_pos F hk z)).le
    by_cases ex : F.Adj x z <;> by_cases ey : F.Adj y z <;>
      simp [common,ex,ey,non]
  linarith only [p,h x y e]

theorem Narrow.links {G : SimpleGraph V} (h : Narrow G F)
    (crit : EdgeCritical G 5) (le : F ≤ G) : ReciprocalLinks F 2 := by
  intro a b e
  exact h.reciprocal crit le e (fun _ hx => (mem_filter.mp hx).2)

end Erdos917
