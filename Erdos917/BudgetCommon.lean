import Erdos917.BudgetGather
import Erdos917.BudgetCross

/-!
# Vertices that see both endpoints of an internal edge
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}
    {C : Finset V}

theorem leaves_low (hd : 0 < d) (half : d ≤ 2*r) (few : (A \ C).card < i)
    (outside : ∀ y ∈ C, G.Adj y p → y = x) : Low G A p d r i := by
  have sub : (A.filter fun y => G.Adj y p) ⊆ (A \ C) ∪ {x} := by
    intro y hy
    obtain ⟨ha,adj⟩ := mem_filter.mp hy
    by_cases m : y ∈ C
    · exact mem_union_right _ (mem_singleton.mpr (outside _ m adj))
    exact mem_union_left _ (mem_sdiff.mpr ⟨ha,m⟩)
  have raw := (card_le_card sub).trans (card_union_le _ _)
  rw [card_singleton] at raw
  have t : degreeOn G A p ≤ i := by unfold degreeOn; omega
  have est := Nat.mul_le_mul_left d t
  unfold Low
  by_cases two : 2 ≤ d
  · have b := Nat.mul_le_mul_right i half
    omega
  · have ed : d = 1 := by omega
    have bound := Nat.mul_le_mul_right i (show 2 ≤ 2*r by omega)
    rw [ed] at est ⊢
    omega

theorem CoverSupply.active_set (l : CoverSupply G a A U S P d r i)
    (h : CoverMatch G A U f) (an : Anchors F a b c A B)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (hd : 0 < d) (half : d ≤ 2*r) (sub : C ⊆ A)
    (act : ∀ x ∈ C, SeesEdge G B x)
    (ind : ∀ x ∈ C, ∀ y ∈ C, ¬G.Adj x y) :
    i ≤ (A \ C).card := by
  by_contra! few
  have priv (x) (hx : x ∈ C) (xs : x ∈ S) :
      ∃ p ∈ P, G.Adj x p ∧ ∀ y ∈ C, G.Adj y p → y = x := by
    obtain ⟨p,ap,xp,only⟩ := private_miss an crit le nar (sub hx)
    have uniq (y) (hy : y ∈ C) : G.Adj y p → y = x := only _ (sub hy) (act y hy)
    exact ⟨p,l.small ap xs xp (leaves_low hd half few uniq),xp,uniq⟩
  have lower := l.gather h sub ind priv
  omega

theorem CoverSupply.pair (l : CoverSupply G a A U S P d r i)
    (h : CoverMatch G A U f) (an : Anchors F a b c A B)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (hd : 0 < d) (half : d ≤ 2*r) (hx : x ∈ B) (hy : y ∈ B) (xy : G.Adj x y) :
    i ≤ lackIn G A x + lackIn G A y := by
  let C := A.filter fun z => G.Adj z x ∧ G.Adj z y
  have sub : C ⊆ A := filter_subset _ _
  have seen (z) (hz : z ∈ C) : SeesEdge G B z := ⟨x,hx,y,hy,xy,(mem_filter.mp hz).2⟩
  have ind (p) (hp : p ∈ C) (q) (hq : q ∈ C) : ¬G.Adj p q :=
    no_cross an crit le nar hx hy xy (sub hp) (sub hq)
      (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2
      (mem_filter.mp hq).2.1 (mem_filter.mp hq).2.2
  have small := l.active_set h an crit le nar hd half sub seen ind
  let R := A.filter fun z => ¬G.Adj x z
  let T' := A.filter fun z => ¬G.Adj y z
  have inc : A \ C ⊆ R ∪ T' := by
    intro z hz
    obtain ⟨ha,hc⟩ := mem_sdiff.mp hz
    by_cases e : G.Adj x z
    · exact mem_union_right _ (mem_filter.mpr ⟨ha,fun g =>
        hc (mem_filter.mpr ⟨ha,e.symm,g.symm⟩)⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨ha,e⟩)
  exact small.trans ((card_le_card inc).trans (card_union_le _ _))

end Erdos917.Budget
