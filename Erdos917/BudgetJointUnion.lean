import Erdos917.BudgetContactUnion

/-!
# A union bound with one error term for all five-cycles
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q C : Finset V} {d r i j : ℕ} {f g : V → V}
    {D Y : Finset V} {L R : V → V} {z u v : V}

theorem Shared.common_rows (h : Shared G F a b c A D L R) (le : F ≤ G) (hy : y ∈ D) :
    (jointly F A y (L y) (R y)).card +
      lackIn (restricted G A D (cycle b c L R)) A y ≤ A.card := by
  let T := jointly F A y (L y) (R y)
  have sub : T ⊆ A := filter_subset _ _
  have inc : (A.filter (fun x => ¬(restricted G A D (cycle b c L R)).Adj y x)) ⊆ A \ T := by
    intro x m
    obtain ⟨hx,no⟩ := mem_filter.mp m
    refine mem_sdiff.mpr ⟨hx,?_⟩
    intro yes
    obtain ⟨xy,xl,xr⟩ := (mem_filter.mp yes).2
    apply no
    refine ⟨le xy.symm,fun _ k => ((h.groups le).notin hx k).elim,?_⟩
    intro _ _ z hz
    simp only [cycle,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    · exact le (h.triangle.rows _ hx).1.symm
    · exact le (h.triangle.rows _ hx).2.symm
    · exact le xl
    · exact le xy
    · exact le xr
  change T.card + _ ≤ _
  have c := card_le_card inc
  have d := card_sdiff_add_card_eq_card sub
  unfold lackIn
  omega

variable [Fintype V]

theorem Shared.union_deficit (h : Shared G F a b c A D L R)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (stable : MaxStable G A U) (adm : Admissible G a A U 1 1 i) :
    (∑ y ∈ D, ((jointly F A y (L y) (R y)).card+i-A.card)) ≤ i-(A \ U).card := by
  obtain ⟨_,bin⟩ := Anchors.binary (B := ∅) h.triangle crit le nar
  obtain ⟨_,k⟩ := stable.matching bin
  have cost := (h.groups le).deficit crit adm k (h.quiet crit le nar)
  refine (sum_le_sum ?_).trans cost
  intro y hy
  have one := h.common_rows le hy
  omega

theorem Shared.union_total (h : Shared G F a b c A D L R)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (stable : MaxStable G A U) (adm : Admissible G a A U 1 1 i) :
    (∑ y ∈ D, (jointly F A y (L y) (R y)).card) + D.card*i ≤
      D.card*A.card+(i-(A \ U).card) := by
  let n (y) := (jointly F A y (L y) (R y)).card
  have part (y) (_ : y ∈ D) : n y+i ≤ A.card+(n y+i-A.card) := by omega
  have raw := sum_le_sum part
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul] at raw
  exact raw.trans (Nat.add_le_add_left (h.union_deficit crit le nar stable adm) _)

end Erdos917.Budget
