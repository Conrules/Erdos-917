import Erdos917.BudgetPrivate
import Erdos917.BudgetCharge

/-!
# Counting unused vertices that do not see an edge on the other side
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}

def Assigned (G : SimpleGraph V) (A B : Finset V) (f : V → V) (x p : V) : Prop :=
  (p ∈ A ∧ f p = x) ∨
  (p ∉ A ∧ SeesEdge G B x ∧ G.Adj x p ∧
    ∀ y ∈ A, SeesEdge G B y → G.Adj y p → y = x)

theorem Assigned.unique (ha : x ∈ A)
    (u : Assigned G A B f x p) (v : Assigned G A B f y p) : x = y := by
  rcases u with ⟨m,e⟩|⟨n,s,t,k⟩ <;> rcases v with ⟨m',e'⟩|⟨n',s',t',k'⟩
  · exact e.symm.trans e'
  · exact (n' m).elim
  · exact (n m').elim
  · exact k' x ha s t

theorem CoverSupply.assign (l : CoverSupply G a A U S P d r i)
    (h : Preferred G A B U f) (an : Anchors F a b c A B)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F) (la : Light G A B d r i)
    (hx : x ∈ S \ freeQuiet G A B U f) :
    ∃ p ∈ P, Assigned G A B f x p := by
  obtain ⟨xs,no⟩ := mem_sdiff.mp hx
  by_cases m : x ∈ (A \ U).image f
  · obtain ⟨p,hp,e⟩ := mem_image.mp m
    exact ⟨p,l.internal h.toCoverMatch hp (e.symm ▸ xs),.inl ⟨(mem_sdiff.mp hp).1,e⟩⟩
  have free : x ∈ unused A U f := mem_sdiff.mpr ⟨l.sub xs,m⟩
  have sees : SeesEdge G B x := by
    by_contra u
    exact no (mem_filter.mpr ⟨free,u⟩)
  obtain ⟨p,m,n,adj,priv⟩ := l.private_unused h an crit le nar la xs free sees
  exact ⟨p,m,.inr ⟨n,sees,adj,priv⟩⟩

theorem CoverSupply.free (l : CoverSupply G a A U S P d r i)
    (h : Preferred G A B U f) (an : Anchors F a b c A B)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F) (la : Light G A B d r i) :
    i - (A \ U).card ≤ (freeQuiet G A B U f).card := by
  let R := S \ freeQuiet G A B U f
  choose k mk hk using fun x : R => l.assign h an crit le nar la x.property
  have inj : Function.Injective k := by
    intro x y eq
    have u := hk x
    rw [eq] at u
    exact Subtype.ext (Assigned.unique (l.side (mem_sdiff.mp x.property).1) u (hk y))
  have size := Fintype.card_le_of_injective (fun x => (⟨k x,mk x⟩ : P))
    (fun x y e => inj (congrArg Subtype.val e))
  rw [Fintype.card_coe,Fintype.card_coe] at size
  have aux : S ⊆ R ∪ freeQuiet G A B U f := by
    intro x hx
    by_cases e : x ∈ freeQuiet G A B U f
    · exact mem_union_right _ e
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,e⟩)
  have step := (card_le_card aux).trans (card_union_le _ _)
  have raw := l.count
  omega

theorem CoverSupply.quiet (l : CoverSupply G a A U S P d r i)
    (h : Preferred G A B U f) (an : Anchors F a b c A B)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F) (la : Light G A B d r i)
    (size : 3 ≤ i) : i ≤ (Erdos917.quiet G A B).card := by
  have lower := l.free h an crit le nar la
  have step := h.toCoverMatch.quiet_count an crit le nar (size.trans l.le)
  omega

theorem no_heavy [Fintype V] (an : Anchors F a b c A B)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (l : CoverSupply G a A U S P d r i) (m : CoverSupply G b B W T Q d r j)
    (rate : r ≤ d) (la : Light G A B d r i) (lb : Light G B A d r j)
    (size : 3 ≤ j) : i * j ≤ holes G A B := by
  obtain ⟨_,ma⟩ := an.binary crit le nar
  obtain ⟨_,mb⟩ := an.reverse.binary crit le nar
  obtain ⟨_,fa⟩ := l.stable.matching ma
  obtain ⟨_,fb⟩ := m.stable.matching mb
  obtain ⟨_,ha⟩ := fa.preferred B
  obtain ⟨_,hb⟩ := fb.preferred A
  have cut := of_anchors (an.subsets le (Subset.refl A) (Subset.refl B)) crit
  exact CoverSupply.light cut l m rate la lb ha.toCoverMatch hb.toCoverMatch
    (l.free ha an crit le nar la) (m.quiet hb an.reverse crit le nar lb size)

end Erdos917.Budget
