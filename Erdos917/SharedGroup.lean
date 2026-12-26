import Erdos917.SharedCount
import Erdos917.ShiftedGreedy

/-!
# Missing degrees within the two selected families

All selected points and the third reached shore have a common
color. Each selected point also misses its own target set, except
for one allowed adjacency. The three sets being counted are disjoint.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c p w : V}
    {A T P Q W X : Finset V} {m l : ℕ}

theorem private_price (sep : Disjoint A T) (no : ∀ x ∈ A, ¬F.Adj p x)
    (few : T.card ≤ lackIn F T p + 1) :
    (A.card : ℝ) + T.card ≤ cost F 4 p := by
  let B := T.filter (fun y => ¬F.Adj p y)
  have dis : Disjoint A B := sep.mono_right (filter_subset _ _)
  have sub : A ∪ B ⊆ absent F p := by
    intro x hx
    apply (mem_absent F).mpr
    exact (mem_union.mp hx).elim (no x) (fun e => (mem_filter.mp e).2)
  have pay : A.card+B.card ≤ lack F p :=
    (card_union_of_disjoint dis).symm.le.trans (card_le_card sub)
  change T.card ≤ B.card+1 at few
  unfold cost
  norm_cast
  omega

structure SharedGroup (G F : SimpleGraph V) (a b c : V) (P Q : Finset V) : Prop where
  left : ∀ p ∈ P, ¬F.Adj a p ∧ p ∉ shore F a b c
  right : ∀ p ∈ Q, F.Adj a p ∧ ¬F.Adj b p ∧ p ∉ shore F b a c
  priceP : ∀ p ∈ P,
    (P.card : ℝ)+Q.card+(reached G F c a b).card+P.card ≤ cost F 4 p
  priceQ : ∀ p ∈ Q,
    (P.card : ℝ)+Q.card+(reached G F c a b).card+Q.card ≤ cost F 4 p

theorem shared_group (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (hw : w ∈ common3 F a b c)
    (x : Assigned G F a b (shore F a b c) (reached G F a b c) m W)
    (y : Assigned G F b a (shore F b c a) (reached G F b c a) l X) :
    SharedGroup G F a b c (W ∩ contact G (common3 F a b c)) (X ∩ contact G (common3 F a b c)) := by
  let P := W ∩ contact G (common3 F a b c)
  let Q := X ∩ contact G (common3 F a b c)
  let R := reached G F c a b
  let B := P ∪ Q ∪ R
  have offA (p) (h : p ∈ P) := x.exterior p (mem_inter.mp h).1
  have offB (p) (h : p ∈ Q) := y.exterior p (mem_inter.mp h).1
  have onA (p) (h : p ∈ Q) := y.visible p (mem_inter.mp h).1
  have onB (p) (h : p ∈ P) := x.visible p (mem_inter.mp h).1
  have sees (p) (h : p ∈ R) := ((mem_shore F).mp (reached_shore h)).2.2
  have pq : Disjoint P Q := disjoint_left.mpr fun p u v => (offA p u).1 (onA p v).1
  have dis : Disjoint (P ∪ Q) R := by
    refine disjoint_left.mpr fun p u v => ?_
    exact (mem_union.mp u).elim (fun j => (offA p j).1 (sees p v).1)
      (fun j => (offB p j).1 (sees p v).2)
  obtain ⟨f,hf,rcol,qcol,pcol⟩ := t.shared_color crit pair le hw
  have same (z) (h : z ∈ B) : f z = f c := by
    rcases mem_union.mp h with m | m
    · rcases mem_union.mp m with u | u
      · exact pcol _ (mem_inter.mp u).2 (onB z u).1 (onB z u).2 (x.hit (mem_inter.mp u).1)
      · exact qcol _ (mem_inter.mp u).2 (onA z u).1 (onA z u).2 (y.hit (mem_inter.mp u).1)
    exact rcol z m
  have ind (z) (hz : z ∈ B) (hza : z ≠ a) (hzb : z ≠ b) (u) (hu : u ∈ B) : ¬F.Adj z u :=
    fun e => hf.validAt ⟨hza,hzb⟩ (le e) ((same z hz).trans (same u hu).symm)
  have cnt : (B.card : ℝ) = (P.card : ℝ)+Q.card+R.card := by
    rw [show B = P ∪ Q ∪ R from rfl,card_union_of_disjoint dis,card_union_of_disjoint pq]
    push_cast
    rfl
  refine ⟨offA,fun p h => ⟨(onA p h).1,(offB p h).1,?_⟩,?_,?_⟩
  · rw [shore_swap F b a c]
    exact (offB p h).2
  · intro p hp
    have sep : Disjoint B (reached G F a b c) := by
      refine disjoint_left.mpr fun z hz mem => ?_
      have k := reached_shore mem
      have r := (mem_shore F).mp k
      rcases mem_union.mp hz with e | e
      · exact (mem_union.mp e).elim (fun j => (offA z j).2 k) (fun j => r.2.1 (onA z j).1)
      exact r.2.1 (sees z e).1
    have pay := private_price sep (ind p (mem_union_left _ (mem_union_left _ hp))
      (onB p hp).2 (onB p hp).1.ne.symm) (x.private_row p (mem_inter.mp hp).1)
    rw [cnt] at pay
    have bound : P.card ≤ (reached G F a b c).card := (card_le_card inter_subset_left).trans x.size
    exact (add_le_add le_rfl (Nat.cast_le.mpr bound)).trans pay
  intro p hp
  have sep : Disjoint B (reached G F b c a) := by
    refine disjoint_left.mpr fun z hz mem => ?_
    have k := reached_shore mem
    have r := (mem_shore F).mp k
    rcases mem_union.mp hz with e | e
    · exact (mem_union.mp e).elim (fun j => r.2.1 (onB z j).1) (fun j => (offB z j).2 k)
    exact r.2.1 (sees z e).2
  have pay := private_price sep (ind p (mem_union_left _ (mem_union_right _ hp))
    (onA p hp).1.ne.symm (onA p hp).2) (y.private_row p (mem_inter.mp hp).1)
  rw [cnt] at pay
  have bound : Q.card ≤ (reached G F b c a).card := (card_le_card inter_subset_left).trans y.size
  exact (add_le_add le_rfl (Nat.cast_le.mpr bound)).trans pay

end Erdos917
