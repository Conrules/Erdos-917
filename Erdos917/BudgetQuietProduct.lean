import Erdos917.BudgetQuietStep

/-!
# The reserve product with separate terms for both internal cover matchings
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q C : Finset V} {d r i j : ℕ} {f g : V → V}

theorem quiet_bound (an : Anchors F a b c A B)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (l : CoverSupply G a A U S P d r i) (m : CoverSupply G b B W T Q d r j)
    (hd : 0 < d) (rate : r ≤ d) (half : d ≤ 2*r) :
    QuietBound G A B U W d r i j := by
  induction i using Nat.strong_induction_on generalizing A U S P B W T Q j with
  | h i ih =>
    induction j using Nat.strong_induction_on generalizing B W T Q with
    | h j jh =>
      rcases l.floor.eq_or_lt with e|more
      · exact quiet_at_cover an crit le nar l m rate e.symm
      rcases m.floor.eq_or_lt with e|most
      · exact (quiet_at_cover an.reverse crit le nar m l rate e.symm).reverse
      by_cases lb : Window G B W U d r j
      · by_cases la : Window G A U W d r i
        · exact quiet_windows an crit le nar l m hd rate half more most la lb
        · obtain ⟨B',W',T',Q',j',sub,lt,smaller,pay⟩ :=
            quiet_step an.reverse crit le nar m l rate half most la
          have src := an.subsets (le_refl F) (Subset.refl A) sub
          exact (pay (jh j' lt src smaller).reverse).reverse
      · obtain ⟨A',U',S',P',i',sub,lt,smaller,pay⟩ :=
          quiet_step an crit le nar l m rate half more lb
        have src := an.subsets (le_refl F) sub (Subset.refl B)
        exact pay (ih i' lt src smaller m)

variable [Fintype V]

/-- Only the product of the residual dimensions uses the rate r/d.
Each eligible vertex opposite a matched edge has unit weight.
The last term permits two repeated counts per pair of matching edges. -/
theorem Admissible.quiet_product (an : Anchors F a b c A B)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (left : MaxStable G A U) (right : MaxStable G B W)
    (ma : ∀ z ∈ A, ¬G.Adj a z) (mb : ∀ z ∈ B, ¬G.Adj b z)
    (l : Admissible G a A U d r i) (m : Admissible G b B W d r j)
    (hd : 0 < d) (rate : r ≤ d) (half : d ≤ 2*r) :
    r * ((i - (A \ U).card)*(j - (B \ W).card)) +
      d*((A \ U).card * (quiet G B A).card + (B \ W).card * (quiet G A B).card) ≤
    d*(holes G A B + 2*(A \ U).card*(B \ W).card) := by
  obtain ⟨_,_,u⟩ := l.supply left ma
  obtain ⟨_,_,w⟩ := m.supply right mb
  exact quiet_bound an crit le nar u w hd rate half

theorem full_quiet (an : Anchors F a b c A B)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (left : MaxStable G A U) (right : MaxStable G B W)
    (ma : ∀ z ∈ A, ¬G.Adj a z) (mb : ∀ z ∈ B, ¬G.Adj b z)
    (l : Largest G a A U 1 1 i) (m : Largest G b B W 1 1 j) :
    (i - (A \ U).card)*(j - (B \ W).card) +
      ((A \ U).card * (quiet G B A).card + (B \ W).card * (quiet G A B).card) ≤
    holes G A B + 2*(A \ U).card*(B \ W).card := by
  simpa only [one_mul] using Admissible.quiet_product an crit le nar left right ma mb
    l.toAdmissible m.toAdmissible (by decide) (by decide) (by decide)

end Erdos917.Budget
