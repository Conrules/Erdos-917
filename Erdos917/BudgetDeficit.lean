import Erdos917.BudgetSpokeRank
import Erdos917.BudgetObstruction

/-!
# Summing the positive deficits at the triangle neighborhood
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}
    {D Y : Finset V}

/-- Keep the common neighbors whose missing degrees lie strictly below
the degree level. Empty sets and the zero-reserve case are included. -/
theorem CoverSupply.deficits (l : CoverSupply G a A U S P d r i)
    (an : Anchors G a b c A D) (all : ∀ y ∈ D, G.Adj b y) (crit : EdgeCritical G 5)
    (h : CoverMatch G A U f) (quiet : ∀ y ∈ D, ¬SeesEdge G A y)
    (light : Light G A D d 1 (allowanceAt d r (A \ U).card i)) :
    (∑ y ∈ D, (i - lackIn G A y)) ≤ i - (A \ U).card := by
  let Y := D.filter (fun y => lackIn G A y < i)
  have sub : Y ⊆ D := filter_subset _ _
  have small : Light G A Y d 1 (allowanceAt d r (A \ U).card i) :=
    fun y m => light y (sub m)
  have cost := l.spoke_cost (an.subsets (le_refl G) (Subset.refl A) sub)
    (fun y m => all y (sub m)) crit small h (fun y m => quiet y (sub m))
  have red : (∑ y ∈ Y, (i-lackIn G A y)) = ∑ y ∈ D, (i-lackIn G A y) := by
    apply sum_subset sub
    intro y m n
    have a : ¬lackIn G A y < i := fun lt => n (mem_filter.mpr ⟨m,lt⟩)
    omega
  have eq : (∑ y ∈ Y, (i-lackIn G A y)) + holes G A Y = i*Y.card := by
    rw [holes_reverse,holes,← sum_add_distrib]
    rw [sum_congr rfl (g := fun _ => i) (fun y m =>
      Nat.sub_add_cancel (le_of_lt (mem_filter.mp m).2)),sum_const,smul_eq_mul,Nat.mul_comm]
  rw [← red]
  omega

theorem CoverSupply.full_deficit (l : CoverSupply G a A U S P 1 1 i)
    (an : Anchors G a b c A D) (all : ∀ y ∈ D, G.Adj b y) (crit : EdgeCritical G 5)
    (h : CoverMatch G A U f) (quiet : ∀ y ∈ D, ¬SeesEdge G A y) :
    (∑ y ∈ D, (i - lackIn G A y)) ≤ i - (A \ U).card := by
  let Y := D.filter (fun y => lackIn G A y < i)
  have sub : Y ⊆ D := filter_subset _ _
  have light : Light G A Y 1 1 (allowanceAt 1 1 (A \ U).card i) := by
    intro y m
    simpa [allowanceAt] using (mem_filter.mp m).2
  have main := l.deficits (an.subsets (le_refl G) (Subset.refl A) sub)
    (fun y m => all y (sub m)) crit h (fun y m => quiet y (sub m)) light
  refine le_trans (le_of_eq (Eq.symm (sum_subset sub ?_))) main
  intro y m n
  have a : ¬lackIn G A y < i := fun lt => n (mem_filter.mpr ⟨m,lt⟩)
  omega

theorem Admissible.full_deficit [Fintype V] (l : Admissible G a A U 1 1 i)
    (an : Anchors G a b c A D) (all : ∀ y ∈ D, G.Adj b y) (crit : EdgeCritical G 5)
    (miss : ∀ z ∈ A, ¬G.Adj a z) (h : CoverMatch G A U f)
    (quiet : ∀ y ∈ D, ¬SeesEdge G A y) :
    (∑ y ∈ D, (i - lackIn G A y)) ≤ i - (A \ U).card := by
  obtain ⟨_,_,s⟩ := l.supply h.stable miss
  exact s.full_deficit an all crit h quiet

end Erdos917.Budget
