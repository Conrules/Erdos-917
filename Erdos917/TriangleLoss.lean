import Erdos917.Shore

/-!
# A local obstruction on every triangle

Assign to each anchor a threshold allowed by its missing degree
and its two pair overlaps. Two of the three anchors must pay the
product of their thresholds in their respective row losses.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {F G : SimpleGraph V} {a b c : V} {p q r : ℕ}

/-- A lower bound for the independent-set excess test. -/
def Fits (F : SimpleGraph V) (a b c : V) (p : ℕ) : Prop :=
  3*p + 2 + 2*(overlap F a b + overlap F a c) ≤ lack F a

theorem Fits.swap (h : Fits F a b c p) : Fits F a c b p := by
  unfold Fits at *
  rw [Nat.add_comm (overlap F a c)]
  exact h

theorem Fits.shore (h : Fits F a b c p) :
    lack F a + 3*p ≤ 2 * (Erdos917.shore F a b c).card := by
  have le := shore_bound F a b c
  unfold Fits at h
  omega

theorem Narrow.pair_loss (h : Narrow G F) (crit : EdgeCritical G 5) (le : F ≤ G)
    (ab : F.Adj a b) (ac : F.Adj a c) (bc : F.Adj b c)
    (pa : Fits F a b c p) (pb : Fits F b a c q)
    (same : SmallCover G (shore F a b c) p ↔ SmallCover G (shore F b a c) q) :
    p*q ≤ rowLoss F a ∧ p*q ≤ rowLoss F b := by
  have bound := (shore_anchors ab ac bc).cover_test crit le h
    (fun _ hx => ((mem_shore F).mp hx).2.1) (fun _ hy => ((mem_shore F).mp hy).2.1)
    pa.shore pb.shore same
  constructor
  · exact bound.trans (holes_row F (fun _ hx => ((mem_shore F).mp hx).2.1)
      (fun _ hy => ((mem_shore F).mp hy).2.2.1))
  · rw [holes_reverse] at bound
    exact bound.trans (holes_row F (fun _ hx => ((mem_shore F).mp hx).2.1)
      (fun _ hy => ((mem_shore F).mp hy).2.2.1))

/-- Any three thresholds are allowed. No matching hypothesis occurs. -/
theorem Narrow.triangle_loss (h : Narrow G F) (crit : EdgeCritical G 5) (le : F ≤ G)
    (ab : F.Adj a b) (ac : F.Adj a c) (bc : F.Adj b c)
    (pa : Fits F a b c p) (pb : Fits F b a c q) (pc : Fits F c a b r) :
    (p*q ≤ rowLoss F a ∧ p*q ≤ rowLoss F b) ∨
    (p*r ≤ rowLoss F a ∧ p*r ≤ rowLoss F c) ∨
    (q*r ≤ rowLoss F b ∧ q*r ≤ rowLoss F c) := by
  by_cases eq : SmallCover G (shore F a b c) p ↔ SmallCover G (shore F b a c) q
  · exact .inl (h.pair_loss crit le ab ac bc pa pb eq)
  by_cases eq' : SmallCover G (shore F a b c) p ↔ SmallCover G (shore F c a b) r
  · rw [shore_swap F a b c] at eq'
    exact .inr (.inl (h.pair_loss crit le ac ab bc.symm pa.swap pc eq'))
  right
  right
  apply h.pair_loss crit le bc ab.symm ac.symm pb.swap pc.swap
  rw [shore_swap F b c a,shore_swap F c b a]
  tauto

theorem Narrow.two_rows (h : Narrow G F) (crit : EdgeCritical G 5) (le : F ≤ G)
    (ab : F.Adj a b) (ac : F.Adj a c) (bc : F.Adj b c)
    (pa : Fits F a b c p) (pb : Fits F b a c p) (pc : Fits F c a b p) :
    p^2 ≤ rowLoss F a ∨ p^2 ≤ rowLoss F b := by
  rw [sq]
  rcases h.triangle_loss crit le ab ac bc pa pb pc with t | t | t
  · exact Or.inl t.1
  · exact Or.inl t.1
  · exact Or.inr t.1

end Erdos917
