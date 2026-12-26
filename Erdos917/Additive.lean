import Erdos917.Bills

/-!
# Adding the rank and matching contributions

For two shores of an anchor triangle let m be the minimum cover
size in a shore and let d be the positive part of twice its
independence number minus the missing degree of its anchor.
The product of the two values m+d is a lower bound on the
missing cross pairs. We also retain a stronger asymmetric version.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {F G : SimpleGraph V} {a b c : V}
    {A B U W : Finset V} {f g : V → V}

/-- The rank contribution and both counts of matching charges. -/
theorem Anchors.additive (h : Anchors F a b c A B) (crit : EdgeCritical G 5)
    (le : F ≤ G) (ma : ∀ z ∈ A, ¬F.Adj a z) (mb : ∀ z ∈ B, ¬F.Adj b z)
    (u : CoverMatch G A U f) (w : CoverMatch G B W g) :
    (2 * U.card - lack F a) * (2 * W.card - lack F b) +
      ((A \ U).card * (quiet G B A).card + (B \ W).card * (freeQuiet G A B U f).card) ≤
      Erdos917.holes G A B := by
  obtain ⟨T,eq,eligible⟩ := u.charges w ma mb
  rw [← eq]
  exact h.charge_bound crit le u.stable.sub w.stable.sub
    (fun x hx => ma _ (u.stable.sub hx)) (fun y hy => mb _ (w.stable.sub hy))
    u.stable.ind w.stable.ind T eligible

/-- One direction retains the actual number of vertices seeing no edge
in the other shore. The assertion also holds with the shores swapped. -/
theorem Anchors.additive_cover (h : Anchors F a b c A B) (crit : EdgeCritical G 5)
    (le : F ≤ G) (nar : Narrow G F) (ma : ∀ z ∈ A, ¬F.Adj a z)
    (mb : ∀ z ∈ B, ¬F.Adj b z) (u : MaxStable G A U) (w : MaxStable G B W) :
    (2 * U.card - lack F a) * ((B \ W).card + (2 * W.card - lack F b)) +
      (A \ U).card * (quiet G B A).card ≤ Erdos917.holes G A B := by
  obtain ⟨g₁,b₁⟩ := h.binary crit le nar
  obtain ⟨g₂,b₂⟩ := h.reverse.binary crit le nar
  obtain ⟨m₁,h₁⟩ := u.matching b₁
  obtain ⟨m₂,h₂⟩ := w.matching b₂
  obtain ⟨m,pref⟩ := h₁.preferred B
  have pay := pref.free_bound h crit le nar ma
  refine le_trans ?_ (h.additive crit le ma mb pref.toCoverMatch h₂)
  nlinarith only [Nat.mul_le_mul_left (B \ W).card pay]

theorem Anchors.cover_product (h : Anchors F a b c A B) (crit : EdgeCritical G 5)
    (le : F ≤ G) (nar : Narrow G F) (ma : ∀ z ∈ A, ¬F.Adj a z)
    (mb : ∀ z ∈ B, ¬F.Adj b z) (u : MaxStable G A U) (w : MaxStable G B W)
    (large : 3 ≤ B.card) :
    ((A \ U).card + (2 * U.card - lack F a)) *
      ((B \ W).card + (2 * W.card - lack F b)) ≤ Erdos917.holes G A B := by
  obtain ⟨g₁,b₁⟩ := h.reverse.binary crit le nar
  obtain ⟨m₁,h₁⟩ := w.matching b₁
  obtain ⟨m,pref⟩ := h₁.preferred A
  have pay := pref.quiet_bound h.reverse crit le nar large mb
  refine le_trans ?_ (h.additive_cover crit le nar ma mb u w)
  rw [Nat.add_mul, Nat.add_comm ((_ : ℕ) * _)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ pay) _

/-- A form independent of both cover sizes. -/
theorem Anchors.four_holes (h : Anchors F a b c A B) (crit : EdgeCritical G 5)
    (le : F ≤ G) (nar : Narrow G F) (ma : ∀ z ∈ A, ¬F.Adj a z)
    (mb : ∀ z ∈ B, ¬F.Adj b z) (large : 3 ≤ B.card) :
    (2 * A.card - lack F a) * (2 * B.card - lack F b) ≤ 4 * Erdos917.holes G A B := by
  obtain ⟨X,u⟩ := maxStable_exists G A
  obtain ⟨Y,w⟩ := maxStable_exists G B
  have ha := card_sdiff_add_card_eq_card u.sub
  have hb := card_sdiff_add_card_eq_card w.sub
  have lower := h.cover_product crit le nar ma mb u w large
  let l := (A \ X).card + (2 * X.card - lack F a)
  let r := (B \ Y).card + (2 * Y.card - lack F b)
  calc
    _ ≤ 2*l * (2*r) := Nat.mul_le_mul (by unfold l; omega) (by unfold r; omega)
    _ = 4 * (l*r) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 4 lower

end Erdos917
