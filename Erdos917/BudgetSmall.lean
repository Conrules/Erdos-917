import Erdos917.BudgetQuiet

/-!
# Full credit for the cover even on a small second shore
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}

theorem CoverSupply.cap (l : CoverSupply G a A U S P d r i) (h : CoverMatch G A U f) :
    i ≤ U.card := by
  let K := A \ U
  have sub : (K \ P).image f ⊆ U \ S := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    obtain ⟨pk,pn⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨h.mate _ pk,fun e => pn (l.internal h pk e)⟩
  have count := card_le_card sub
  have inj : Set.InjOn f (↑(K \ P) : Set V) :=
    fun _ hx _ hy => h.inj (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1
  rw [card_image_iff.mpr inj] at count
  have s : K ⊆ (K \ P) ∪ P := by
    intro x hx
    by_cases m : x ∈ P
    · exact mem_union_right _ m
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,m⟩)
  have step := (card_le_card s).trans (card_union_le _ _)
  have z := card_sdiff_add_card_eq_card l.sub
  have raw : i + P.card ≤ S.card + K.card := l.count
  omega

theorem CoverSupply.more_quiet (l : CoverSupply G a A U S P d r i)
    (h : Preferred G A B U f) (an : Anchors F a b c A B)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F) (la : Light G A B d r i)
    (more : (A \ U).card < i) : i ≤ (Erdos917.quiet G A B).card := by
  have lower := l.free h an crit le nar la
  by_cases zero : (A \ U).card = 0
  · have sub : freeQuiet G A B U f ⊆ Erdos917.quiet G A B :=
      fun _ hx => h.toCoverMatch.free_subset hx
    have upper := card_le_card sub
    omega
  have cap := l.cap h.toCoverMatch
  have total := card_sdiff_add_card_eq_card l.stable.sub
  have step := h.toCoverMatch.quiet_count an crit le nar (by omega)
  omega

theorem light_full [Fintype V] (an : Anchors F a b c A B)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (l : CoverSupply G a A U S P d r i) (m : CoverSupply G b B W T Q d r j)
    (rate : r ≤ d) (la : Light G A B d r i) (lb : Light G B A d r j)
    (more : (B \ W).card < j) : i * j ≤ holes G A B := by
  obtain ⟨_,ma⟩ := an.binary crit le nar
  obtain ⟨_,mb⟩ := an.reverse.binary crit le nar
  obtain ⟨_,fa⟩ := l.stable.matching ma
  obtain ⟨_,fb⟩ := m.stable.matching mb
  obtain ⟨_,ha⟩ := fa.preferred B
  obtain ⟨_,hb⟩ := fb.preferred A
  have cut := of_anchors (an.subsets le (Subset.refl A) (Subset.refl B)) crit
  exact CoverSupply.light cut l m rate la lb ha.toCoverMatch hb.toCoverMatch
    (l.free ha an crit le nar la) (m.more_quiet hb an.reverse crit le nar lb more)

end Erdos917.Budget
