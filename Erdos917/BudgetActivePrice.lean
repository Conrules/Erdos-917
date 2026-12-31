import Erdos917.BudgetActiveCount

/-!
# Missing pairs between the shore and all possible external private neighbors
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q C : Finset V} {d r i j : ℕ} {f g : V → V}
    {X Y : Finset V}

theorem private_area {t k n e : ℕ} (many : k+1 < t) (size : t ≤ k+e)
    (cost : e*(t-1) ≤ n) : t*t ≤ n + t*(k+1) := by
  have x := Nat.mul_le_mul_right (t-1) size
  have a : (t-1).succ = t := by omega
  have b : t*(t-1) + t = t*t := by rw [← Nat.mul_succ,a]
  have c := Nat.mul_le_mul_left k (Nat.sub_le t 1)
  linarith only [x,cost,b,c]

theorem private_square (G : SimpleGraph V) (stable : MaxStable G A U)
    (ma : ∀ z ∈ A, ¬G.Adj a z) (sub : C ⊆ A) (out : OuterSet G a A X)
    (ind : (A \ U).card+1 < C.card → ∀ x ∈ C, ∀ y ∈ C, ¬G.Adj x y)
    (pr : ∀ x ∈ C, ∃ p, ¬ G.Adj a p ∧ PrivateEntry G C x p) :
    C.card*C.card ≤ holes G X A + C.card*((A \ U).card+1) := by
  by_cases many : (A \ U).card+1 < C.card
  · exact private_area many (private_injection stable ma sub out (ind many) pr)
      (expensive_cost G A X C.card)
  exact (Nat.mul_le_mul_left C.card (le_of_not_gt many)).trans (Nat.le_add_left _ _)

theorem active_square (an : Anchors F a b c A B) (crit : EdgeCritical G 5)
    (le : F ≤ G) (nar : Narrow G F) (stable : MaxStable G A U)
    (ma : ∀ z ∈ A, ¬G.Adj a z) (out : OuterSet G a A X) :
    (activeRows G A B).card*(activeRows G A B).card ≤
      holes G X A + (activeRows G A B).card*((A \ U).card+1) :=
  private_square G stable ma (filter_subset _ _) out
    (fun many _ hx _ hy => active_stable an crit le nar stable many hx hy)
    (fun _ hx => active_private an crit le nar hx)

theorem active_cost (an : Anchors F a b c A B) (crit : EdgeCritical G 5)
    (le : F ≤ G) (nar : Narrow G F) (stable : MaxStable G A U)
    (ma : ∀ z ∈ A, ¬G.Adj a z) (out : OuterSet G a A X) :
    (activeRows G A B).card*(activeRows G A B).card ≤
      holes F X A + (activeRows G A B).card*(A \ U).card + A.card := by
  have p := active_square an crit le nar stable ma out
  have h := holes_mono le (Subset.refl X) (Subset.refl A)
  have sz : activeRows G A B ⊆ A := filter_subset _ _
  rw [Nat.mul_add,Nat.mul_one,← Nat.add_assoc] at p
  exact p.trans (Nat.add_le_add (Nat.add_le_add_right h _) (card_le_card sz))

end Erdos917.Budget
