import Erdos917.BudgetOddBound
import Erdos917.BudgetFiveTotal

/-!
# Counting each common neighbor of a linked pair just once
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q C : Finset V} {d r i j : ℕ} {f g : V → V}
    {D Y : Finset V} {L R : V → V} {z u v : V}

noncomputable def together (F : SimpleGraph V) (A : Finset V) (x y : V) :=
  A.filter fun t => F.Adj t x ∧ F.Adj t y

noncomputable def jointly (F : SimpleGraph V) (A : Finset V) (x y z : V) :=
  A.filter fun t => F.Adj t x ∧ F.Adj t y ∧ F.Adj t z

theorem CoverSupply.union_pair (l : CoverSupply G a A U S P d r i)
    (h : CoverMatch G A U f) (an : Anchors F a b c A B)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (hd : 0 < d) (half : d ≤ 2*r) (hx : x ∈ B) (hy : y ∈ B) (xy : G.Adj x y) :
    (together F A x y).card + i ≤ A.card := by
  let T := together F A x y
  have sub : T ⊆ A := filter_subset _ _
  have edges (t) (ht : t ∈ T) : G.Adj t x ∧ G.Adj t y :=
    ⟨le (mem_filter.mp ht).2.1,le (mem_filter.mp ht).2.2⟩
  have seen (t) (ht : t ∈ T) : SeesEdge G B t := ⟨x,hx,y,hy,xy,edges t ht⟩
  have ind (p) (hp : p ∈ T) (q) (hq : q ∈ T) : ¬G.Adj p q :=
    no_cross an crit le nar hx hy xy (sub hp) (sub hq)
      (edges _ hp).1 (edges _ hp).2 (edges _ hq).1 (edges _ hq).2
  have small := l.active_set h an crit le nar hd half sub seen ind
  have sz := card_sdiff_add_card_eq_card sub
  change T.card+i ≤ _
  omega

variable [Fintype V]

theorem Admissible.union_pair (adm : Admissible G a A U d r i)
    (an : Anchors F a b c A B) (miss : ∀ t ∈ A, ¬G.Adj a t)
    (stable : MaxStable G A U)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (hd : 0 < d) (half : d ≤ 2*r) (hx : x ∈ B) (hy : y ∈ B) (xy : G.Adj x y) :
    (together F A x y).card + i ≤ A.card := by
  obtain ⟨_,bin⟩ := an.binary crit le nar
  obtain ⟨_,k⟩ := stable.matching bin
  obtain ⟨_,_,l⟩ := adm.supply stable miss
  exact l.union_pair k an crit le nar hd half hx hy xy

theorem Admissible.union_three (adm : Admissible G a A U d r i)
    (an : Anchors F a b c A B) (miss : ∀ t ∈ A, ¬G.Adj a t)
    (stable : MaxStable G A U)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (hd : 0 < d) (half : d ≤ 2*r)
    (ax : G.Adj a x) (ay : G.Adj a y) (az : G.Adj a z)
    (bx : x ≠ b) (by' : y ≠ b) (bz : z ≠ b)
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) :
    (jointly F A x y z).card + i ≤ A.card+2 := by
  let T := jointly F A x y z
  have sub : T ⊆ A := filter_subset _ _
  obtain ⟨_,bin⟩ := an.binary crit le nar
  obtain ⟨_,k⟩ := stable.matching bin
  change T.card + i ≤ _
  by_cases size : 3 ≤ T.card
  · have odd := odd_cycle xy yz xz xy xy
    have base (u) (hu : u ∈ ({x,y,z,x,y} : Finset V)) : G.Adj a u ∧ u ≠ b := by
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl|rfl|rfl|rfl
      · exact ⟨ax,bx⟩
      · exact ⟨ay,by'⟩
      · exact ⟨az,bz⟩
      · exact ⟨ax,bx⟩
      · exact ⟨ay,by'⟩
    have full (t) (ht : t ∈ T) (u) (hu : u ∈ ({x,y,z,x,y} : Finset V)) : G.Adj t u := by
      obtain ⟨tx,ty,tz⟩ := (mem_filter.mp ht).2
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl|rfl|rfl|rfl
      · exact le tx
      · exact le ty
      · exact le tz
      · exact le tx
      · exact le ty
    have h : JointOdd G a b T :=
      JointOdd.of_set (le an.ab) (fun m => (an.outside a (.inl rfl)).1 (sub m))
        (fun _ m => miss _ (sub m)) (fun _ m => le (an.rows _ (sub m)).1.symm) odd base full
    exact (h.large crit adm k miss hd half sub size).trans (Nat.le_add_right _ _)
  have raw := adm.le
  omega

end Erdos917.Budget
