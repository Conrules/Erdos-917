import Erdos917.PriceDemand
import Erdos917.PrivateBatch
import Erdos917.SingleView

/-!
# Finding many rows with a common lower bound on missing pairs

A private witness from the third shore misses all but one of the
targets. Unless it is the third anchor or misses both the second
and third anchors, it lies in the class seeing the second alone.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}
    {T X : Finset V} {p : V → V} {m i q : ℕ}

theorem PrivateBatch.repeat_row (w : PrivateBatch G F c (shore F c a b) T X p)
    (le : F ≤ G) {z : V} (hz : z ∈ X.image p) :
    T.card ≤ lackIn F (shore F c a b) z + 1 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  have sub : T.erase x ⊆ (shore F c a b).filter (fun y => ¬F.Adj (p x) y) := by
    intro y hy
    obtain ⟨ne,ty⟩ := mem_erase.mp hy
    exact mem_filter.mpr ⟨w.targets.sub ty,fun e => ne (w.only x hx y ty (le e.symm))⟩
  have raw := card_le_card sub
  rw [card_erase_of_mem (w.sub hx)] at raw
  unfold lackIn
  omega

theorem PrivateBatch.many_rows (w : PrivateBatch G F c (shore F c a b) T X p) :
    X.card ≤ (X.image p ∩ singleView F b c a).card + overlap F b c + 1 := by
  have sub : X.image p ⊆ (X.image p ∩ singleView F b c a) ∪
      (absent F b ∩ absent F c) ∪ {c} := by
    intro z hz
    by_cases ez : z = c
    · exact mem_union_right _ (by simp [ez])
    refine mem_union_left _ ?_
    have keep := hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have cz := w.miss _ hx
    by_cases bz : F.Adj b (p x)
    · have az : ¬F.Adj a (p x) := fun e =>
        w.outside x hx ((mem_shore F).mpr ⟨ez,cz,e,bz⟩)
      exact mem_union_left _ (mem_inter.mpr ⟨keep,mem_singleView.mpr ⟨bz,cz,az⟩⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨(mem_absent F).mpr bz,(mem_absent F).mpr cz⟩)
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [card_image_iff.mpr w.inj,card_singleton] at h
  exact h.trans (Nat.add_le_add_right (card_union_le _ _) _)

theorem ShoreData.repeat_rows (s : ShoreData G F c (shore F c a b) m i q) (le : F ≤ G) :
    ∃ H ⊆ singleView F b c a,
      ((shore F c a b).card : ℝ)-q-m-(overlap F b c+5 : ℝ) ≤ H.card ∧
      ∀ p ∈ H, ((shore F c a b).card : ℝ)-q ≤ (lackIn F (shore F c a b) p : ℝ)+1 := by
  by_cases cond : 3 ≤ (shore F c a b).card ∧ m < (shore F c a b).card-q
  · obtain ⟨T,X,p,w,ht,hx⟩ := s.batch cond.1 cond.2
    refine ⟨X.image p ∩ singleView F b c a,inter_subset_right,?_,?_⟩
    · have h : (shore F c a b).card ≤ q+m+overlap F b c+5+
          (X.image p ∩ singleView F b c a).card := by
        have := w.many_rows
        omega
      have cast : ((shore F c a b).card : ℝ) ≤ q+(m : ℝ)+overlap F b c+5+
          (X.image p ∩ singleView F b c a).card := by exact_mod_cast h
      linarith only [cast]
    intro z hz
    have h := w.repeat_row le (mem_inter.mp hz).1
    have raw : ((shore F c a b).card : ℝ) ≤ q+(lackIn F (shore F c a b) z : ℝ)+1 := by
      exact_mod_cast (show (shore F c a b).card ≤ q+lackIn F (shore F c a b) z+1 by omega)
    linarith only [raw]
  refine ⟨∅,empty_subset _,?_,by simp⟩
  have bound : ((shore F c a b).card : ℝ) ≤ q+(m : ℝ)+overlap F b c+5 := by
    exact_mod_cast (show (shore F c a b).card ≤ q+m+overlap F b c+5 by omega)
  rw [card_empty,Nat.cast_zero]
  linarith only [bound]

end Erdos917
