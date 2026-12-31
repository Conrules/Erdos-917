import Erdos917.ProfileBothPrices

/-!
# Paying both witnesses using the actual common neighbors in the third part
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph ColumnElim

variable {V : Type*} {G : SimpleGraph V} {A B C O : Finset V} {x y : V}
  {f : V → Fin 5} {r k : ℕ} {b : B} {a : A}
  {q θ β : ℝ} {i j : Fin 5}

/-- The column of the deleted edge and this point have more common
neighbors in the third part than can be lost from its principal color. -/
def Linked (G : SimpleGraph V) (C : Finset V) (r : ℕ) (u v : V) : Prop :=
  r < (near G C u ∩ near G C v).card

theorem linked_of_sum (big : C.card + r < (near G C x).card + (near G C y).card) :
    Linked G C r x y := by
  rw [← Fintype.card_coe] at big
  unfold Linked
  have h := card_le_univ (near G C x ∪ near G C y)
  have e := card_union_add_card_inter (near G C x) (near G C y)
  omega

theorem View.avoids_linked (c : View G A B C r x y f) {v : V}
    (link : Linked G C r y v) : f v ≠ 2 := by
  intro h
  apply not_lt.mpr c.third
  apply lt_of_lt_of_le link
  apply card_le_card
  intro z hz
  obtain ⟨hy,hv⟩ := mem_inter.mp hz
  exact mem_filter.mpr ⟨hy,fun e =>
    c.no_other (by rw [c.conflict]; decide) (near_iff.mp hv).symm e h⟩

/-- The degree condition also works when the first two sizes differ
by at most the integer margin, including the exact equality case. -/
theorem Parts.linked_close (p : Parts G A B C O q β r) (size : A.card ≤ B.card + r)
    (u v : B) : Linked G C r u.val v.val := by
  have d : (A.card:ℝ) ≤ B.card + (r:ℝ) := by exact_mod_cast size
  have h : (C.card:ℝ) + r < ((near G C u.val).card:ℝ) + (near G C v.val).card := by
    linarith only [p.side,p.other,p.columns u,p.columns v,d,
      near_upper G A u.val,near_upper G A v.val]
  apply linked_of_sum
  exact_mod_cast h

variable [Fintype V]

/-- The hypothesis concerns only the column of the target. -/
theorem Parts.priced_linked (p : Parts G A B C O q β r)
    (crit : EdgeCritical G 5) (adj : G.Adj a.val b.val)
    (bound : 5*k+1 ≤ r) (ok : ¬ Exceptional G G.Adj k a.val b.val)
    (rev : ¬ Exceptional G G.Adj k b.val a.val)
    (left : θ ≤ β) (right : θ ≤ 1-β) (vis : q*relative G A q b.val ≤ θ)
    (link : ∀ v : B, Linked G C r b.val v.val) :
    Priced G A B O r b a := by
  obtain ⟨f,h⟩ := colorable_delete_iff.mp (crit.erase adj)
  obtain ⟨F,proper,hx,t,s⟩ := p.orient
    (regular_tints crit adj h ok bound)
    (regular_tints crit adj.symm h.flip rev bound) h (h.conflict crit.obstructed).symm
  have c := p.view crit proper hx t s
  exact c.priced p crit adj left right vis fun w => c.avoids_linked (link w)

theorem Parts.retained_linked (p : Parts G A B C O q θ r)
    (crit : EdgeCritical G 5) (bound : 5*k+1 ≤ r) (half : θ ≤ 1-θ)
    (link : ∀ v w : B, Linked G C r v.val w.val)
    (b : B) (a : A) (ha : a ∈ retain G A B k b) :
    Priced G A B O r b a := by
  obtain ⟨e,h,g⟩ := mem_filter.mp ha
  exact p.priced_linked crit (near_iff.mp e) bound h g le_rfl half (p.all_first b) (link b)

theorem Parts.retained_close (p : Parts G A B C O q θ r)
    (crit : EdgeCritical G 5) (bound : 5*k+1 ≤ r) (half : θ ≤ 1-θ)
    (size : A.card ≤ B.card + r)
    (b : B) (a : A) (ha : a ∈ retain G A B k b) :
    Priced G A B O r b a :=
  p.retained_linked crit bound half (p.linked_close size) b a ha

end Erdos917.Profile
