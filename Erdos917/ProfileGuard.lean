import Erdos917.ProfileReady
import Erdos917.ProfileCorners

/-!
# Large external neighborhoods and fixed point tests on either shore
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d : ℕ} {q θ β δ E : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}

theorem Ready.enlarge (ok : Ready G A B R h d) (le : h ≤ r) :
    Ready G A B R r d := by
  intro L sub size
  apply le_trans _ (ok L sub size)
  apply tally_mono (Subset.refl _)
  intro e _ miss
  refine ⟨miss.1,?_⟩
  rintro ⟨g,m,fixed⟩
  exact miss.2 ⟨g,⟨m.proper,m.first,m.last,
    ⟨m.left.size,m.left.avoid,fun S => (m.left.rare S).trans le⟩,
    ⟨m.right.size,m.right.avoid,fun S => (m.right.rare S).trans le⟩⟩,fixed⟩

theorem Ready.sample {W : V → Prop} (ok : Ready G A B R r d) (sub : L ⊆ R) (size : L.card ≤ 4)
    (maxd : d ≤ r*r) (m : U ⊆ A) (big : r < U.card)
    (each : ∀ x ∈ U, ∃ Y ⊆ hits G B x, r < Y.card ∧ ∀ y ∈ Y, W y) :
    ∃ x ∈ U, ∃ y ∈ B, G.Adj x y ∧ W y ∧ Pass G r L x y := by
  have upper := (sum_le_sum_of_subset (f := fun x => tally B (Fails G r L x)) m).trans
    ((ok.rows sub size).trans maxd)
  obtain ⟨x,hx,low⟩ : ∃ x ∈ U, tally B (Fails G r L x) ≤ r := by
    by_contra! high
    have ev : U.card * (r+1) ≤ r*r := by
      apply le_trans _ upper
      simpa using (sum_le_sum (s := U) (fun x h => show r+1 ≤ tally B (Fails G r L x)
        from high x h))
    have small : (r+1)*(r+1) ≤ r*r := (Nat.mul_le_mul_right (r+1) big).trans ev
    nlinarith only [small]
  obtain ⟨Y,subY,count,prop⟩ := each x hx
  have few := (tally_mono (p := Fails G r L x) (q := Fails G r L x)
    (subY.trans hits_sub) (fun _ _ u => u)).trans low
  obtain ⟨y,hy,succeed⟩ := Region.select (few.trans_lt count)
  obtain ⟨yb,yx⟩ := hits_iff.mp (subY hy)
  exact ⟨x,hx,y,yb,yx.symm,prop y hy,by_contradiction fun e => succeed ⟨yx.symm,e⟩⟩

/-- A point p touching a in A and seeing more of the other two parts
than the size of either one. R contains all permitted fixed vertices. -/
structure Guard (G : SimpleGraph V) (A B C O R : Finset V) (q β : ℝ) (r d : ℕ)
    (p a : V) : Prop where
  parts : Parts G A B C O q β r
  crit : EdgeCritical G 5
  ready : Ready G A (B ∪ C) R r d
  small : d ≤ r*r
  pos : 0 < r
  kept : B ∪ C ⊆ R
  ext : p ∈ R
  fixed : a ∈ R
  row : a ∈ A
  edge : G.Adj p a
  above : B.card < (hits G B p).card+(hits G C p).card
  other : C.card < (hits G B p).card+(hits G C p).card

theorem Guard.flip (g : Guard G A B C O R q β r d p a) :
    Guard G A C B O R q (1-β) r d p a := by
  refine ⟨g.parts.flip,g.crit,?_,g.small,g.pos,?_,g.ext,g.fixed,g.row,g.edge,?_,?_⟩
  · rw [union_comm]
    exact g.ready
  · rw [union_comm]
    exact g.kept
  · rw [add_comm]
    exact g.other
  · rw [add_comm]
    exact g.above

theorem Guard.many_B (g : Guard G A B C O R q β r d p a) :
    0 < (hits G B p).card := by
  have e := g.other
  have sub : (hits G C p).card ≤ C.card := card_le_card hits_sub
  omega

theorem Guard.kept_four (g : Guard G A B C O R q β r d p a)
    (yb : y ∈ B) (zc : z ∈ C) : ({p,a,y,z} : Finset V) ⊆ R := by
  have yR := g.kept (mem_union_left _ yb)
  have zR := g.kept (mem_union_right _ zc)
  simp [insert_subset_iff,g.ext,g.fixed,yR,zR]

theorem four_size (u v x y : V) : ({u,v,x,y} : Finset V).card ≤ 4 := by
  exact (card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (by simp)) 1)) 1)

end Erdos917.Profile
