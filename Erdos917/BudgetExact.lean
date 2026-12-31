import Erdos917.BudgetSmall
import Erdos917.BudgetStep

/-!
# A two-parameter missing-pair theorem with full cover credit and no additive loss
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}
    {C : Finset V}

variable [Fintype V]

/-- The reserves include the internal vertex covers. The degree allowance
on the first shore is determined by d*k + r*(i-k), with k the cover size.
At full rate this gives exactly i*j nonedges. -/
theorem exact_bound (an : Anchors F a b c A B)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (l : CoverSupply G a A U S P d r i) (m : CoverSupply G b B W T Q d r j)
    (hd : 0 < d) (rate : r ≤ d) (half : d ≤ 2*r) :
    r * (i*j) ≤ d * holes G A B := by
  induction i using Nat.strong_induction_on generalizing A U S P B W T Q j with
  | h i ih =>
    induction j using Nat.strong_induction_on generalizing B W T Q with
    | h j jh =>
      rcases l.floor.eq_or_lt with e|more
      · exact Nat.mul_le_mul rate (at_cover an crit le nar l m hd half e.symm)
      rcases m.floor.eq_or_lt with e|most
      · rw [Nat.mul_comm i j,holes_reverse]
        exact Nat.mul_le_mul rate (at_cover an.reverse crit le nar m l hd half e.symm)
      by_cases lb : Light G B A d r j
      · by_cases la : Light G A B d r i
        · exact Nat.mul_le_mul rate (light_full an crit le nar l m rate la lb most)
        · obtain ⟨B',W',T',Q',j',sub,lt,smaller,pay⟩ :=
            step an.reverse crit le nar m l hd rate half most la
          have src := an.subsets (le_refl F) (Subset.refl A) sub
          have prev := jh j' lt src smaller
          rw [Nat.mul_comm i j',holes_reverse] at prev
          rw [Nat.mul_comm i j,holes_reverse]
          exact first_payment lt.le prev pay
      · obtain ⟨A',U',S',P',i',sub,lt,smaller,pay⟩ :=
          step an crit le nar l m hd rate half more lb
        have src := an.subsets (le_refl F) sub (Subset.refl B)
        have prev := ih i' lt src smaller m
        exact first_payment lt.le prev pay

theorem retained_bound (an : Anchors F a b c A B)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (l : CoverSupply G a A U S P d r i) (m : CoverSupply G b B W T Q d r j)
    (hd : 0 < d) (rate : r ≤ d) (half : d ≤ 2*r) :
    r * (i*j) ≤ d * holes F A B :=
  (exact_bound an crit le nar l m hd rate half).trans
    (Nat.mul_le_mul_left d (holes_mono le (Subset.refl A) (Subset.refl B)))

theorem exact_product (an : Anchors F a b c A B)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (l : CoverSupply G a A U S P 1 1 i) (m : CoverSupply G b B W T Q 1 1 j) :
    i*j ≤ holes G A B := by
  simpa using exact_bound an crit le nar l m (by decide) (by decide) (by decide)

end Erdos917.Budget
