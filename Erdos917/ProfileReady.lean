import Erdos917.ProfileFixed

/-!
# Simultaneous fixed point tests for a core edge
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d : ℕ} {q θ β δ E : ℝ}
  {F : V → V → V → Fin 5} {f : V → Fin 5}

def Pass (G : SimpleGraph V) (r : ℕ) (L : Finset V) (x y : V) : Prop :=
  ∃ f, Dye G x y r f ∧ ∀ z ∈ L, Follows G x y f z

def Fails (G : SimpleGraph V) (r : ℕ) (L : Finset V) (x y : V) : Prop :=
  G.Adj x y ∧ ¬Pass G r L x y

/-- All choices of at most four fixed vertices have at most d bad
ordered targets across the given sets of rows and columns. -/
def Ready (G : SimpleGraph V) (A B R : Finset V) (r d : ℕ) : Prop :=
  ∀ L ⊆ R, L.card ≤ 4 →
    tally (A ×ˢ B) (fun e => Fails G r L e.1 e.2) ≤ d

theorem Ready.restrict (ok : Ready G A B R r d) (sub : W ⊆ B) :
    Ready G A W R r d := by
  intro L h size
  exact le_trans (tally_mono (product_subset_product (Subset.refl _) sub) (fun _ _ u => u))
    (ok L h size)

theorem Ready.rows (ok : Ready G A B R r d) (sub : L ⊆ R) (size : L.card ≤ 4) :
    (∑ x ∈ A, tally B (Fails G r L x)) ≤ d := by
  have e := ok L sub size
  simp only [tally,card_filter,sum_product] at e ⊢
  exact e

theorem Ready.columns (ok : Ready G A B R r d) (sub : L ⊆ R) (size : L.card ≤ 4) :
    (∑ y ∈ B, tally A (fun x => Fails G r L x y)) ≤ d := by
  rw [tally_flip]
  exact ok.rows sub size

variable [Fintype V]

theorem Parts.has_dye (p : Parts G A B C O q β r) (crit : EdgeCritical G 5)
    (bound : 5*k+1 ≤ r) (xa : x ∈ A) (yb : y ∈ B) (xy : G.Adj x y)
    (ok : ¬Exceptional G G.Adj k x y) (rev : ¬Exceptional G G.Adj k y x) :
    ∃ f, Dye G x y r f := by
  obtain ⟨f,h⟩ := colorable_delete_iff.mp (crit.erase xy)
  obtain ⟨g,proper,hx,t,s⟩ := p.orient (a := ⟨x,xa⟩) (b := ⟨y,yb⟩)
    (regular_tints crit xy h ok bound)
    (regular_tints crit xy.symm h.flip rev bound) h (h.conflict crit.obstructed).symm
  exact ⟨g,proper,hx,(proper.conflict crit.obstructed).symm.trans hx,t,s⟩

theorem Parts.ready (p : Parts G A B C O q β r) (crit : EdgeCritical G 5)
    (bound : 5*k+1 ≤ r) (book : Book G r F) (keep : Stable G R r s F) :
    Ready G A (B ∪ C) R r (2*(exceptions G G.Adj k).card+4*s) := by
  intro L sub size
  let bad := fun e : V × V => Exceptional G G.Adj k e.1 e.2
  let T := A ×ˢ (B ∪ C)
  let D := (exceptions G G.Adj k).card
  have first : tally T bad ≤ D := by
    apply card_le_card
    exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  have second : tally T (fun e => bad e.swap) ≤ D := by
    apply card_le_card_of_injOn Prod.swap
    · exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    · exact Prod.swap_injective.injOn
  have both := (tally_or T bad (fun e => bad e.swap)).trans (Nat.add_le_add first second)
  rw [← two_mul] at both
  have lost : tally T (fun e => ∃ z ∈ L, lostTest G r F z e) ≤ 4*s := by
    apply le_trans _ (Nat.mul_le_mul_right s size)
    apply tally_any (R := lostTest G r F) (fun _ _ h => h)
    intro z hz
    apply le_trans _ (keep z (sub hz))
    exact tally_mono (subset_univ _) (fun _ _ u => u)
  apply le_trans _ (Nat.add_le_add both lost)
  apply tally_cover
  intro e he h
  obtain ⟨xa,y⟩ := mem_product.mp he
  by_cases fail : bad e ∨ bad e.swap
  · exact .inl fail
  have ok : ¬Exceptional G G.Adj k e.1 e.2 := fun c => fail (.inl c)
  have rev : ¬Exceptional G G.Adj k e.2 e.1 := fun c => fail (.inr c)
  have col : Dye G e.1 e.2 r (F e.1 e.2) := by
    apply book
    rcases mem_union.mp y with yb|yc
    · exact p.has_dye crit bound xa yb h.1 ok rev
    · exact p.flip.has_dye crit bound xa yc h.1 ok rev
  right
  by_contra no
  exact h.2 ⟨_,col,fun z hz => by_contradiction fun u => no ⟨z,hz,col,u⟩⟩

end Erdos917.Profile
