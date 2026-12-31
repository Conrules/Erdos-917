import Erdos917.BudgetQuietValue
import Erdos917.BudgetQuietSize
import Erdos917.BudgetWindowRank

/-!
# Charging both quiet sets after removing two positions per matching edge
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q C : Finset V} {d r i j : ℕ} {f g : V → V}

def QuietBound (G : SimpleGraph V) (A B U W : Finset V) (d r i j : ℕ) : Prop :=
  QuietValue d r i j (A \ U).card (B \ W).card (quiet G A B).card (quiet G B A).card
    (holes G A B)

theorem QuietBound.reverse (h : QuietBound G A B U W d r i j) :
    QuietBound G B A W U d r j i := by
  unfold QuietBound at *
  rw [holes_reverse]
  exact h.flip

theorem quiet_at_cover (an : Anchors F a b c A B)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (l : CoverSupply G a A U S P d r i) (m : CoverSupply G b B W T Q d r j)
    (rate : r ≤ d) (eq : i = (A \ U).card) :
    QuietBound G A B U W d r i j := by
  obtain ⟨_,ma⟩ := an.binary crit le nar
  obtain ⟨_,mb⟩ := an.reverse.binary crit le nar
  obtain ⟨f,fa⟩ := l.stable.matching ma
  obtain ⟨_,fb⟩ := m.stable.matching mb
  obtain ⟨Z,cnt,ok⟩ := fa.charges fb l.miss m.miss
  refine QuietValue.of_free rate (free_quiet_size G A B U f) ?_
  rw [eq,Nat.sub_self,zero_mul,zero_add,←cnt,holes_card]
  apply card_le_card
  intro e he
  exact mem_filter.mpr ⟨mem_product.mpr ⟨(ok _ he).1,(ok _ he).2.1⟩,(ok _ he).2.2.1⟩

theorem quiet_windows (an : Anchors F a b c A B)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (l : CoverSupply G a A U S P d r i) (m : CoverSupply G b B W T Q d r j)
    (hd : 0 < d) (rate : r ≤ d) (half : d ≤ 2*r)
    (more : (A \ U).card < i) (most : (B \ W).card < j)
    (la : Window G A U W d r i) (lb : Window G B W U d r j) :
    QuietBound G A B U W d r i j := by
  obtain ⟨_,ma⟩ := an.binary crit le nar
  obtain ⟨_,mb⟩ := an.reverse.binary crit le nar
  obtain ⟨f,fa⟩ := l.stable.matching ma
  obtain ⟨_,fb⟩ := m.stable.matching mb
  obtain ⟨Z,cnt,ok⟩ := fa.charges fb l.miss m.miss
  have cut := of_anchors (an.subsets le (Subset.refl A) (Subset.refl B)) crit
  refine QuietValue.of_free rate (free_quiet_size G A B U f) ?_
  rw [←cnt]
  exact CoverSupply.window_charged cut l m hd rate half more most la lb Z ok

end Erdos917.Budget
