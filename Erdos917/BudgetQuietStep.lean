import Erdos917.BudgetQuietBase

/-!
# Keeping the full count of quiet vertices when the shores shrink
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q C : Finset V} {d r i j : ℕ} {f g : V → V}

/-- The vertex removed by the single-row step lies in the independent set.
Deleting a vertex of the cover could lose too many of the counted pairs. -/
theorem quiet_restore_single (l : CoverSupply G a A U S P d r (i+1))
    (m : CoverSupply G b B W T Q d r j) (rate : r ≤ d)
    (more : (A \ U).card < i+1) (hx : x ∈ U)
    (pay : 1 * allowanceAt d r (B \ W).card j ≤ d * lackIn G B x)
    (prev : QuietBound G (A.erase x) B (U.erase x) W d r i j) :
    QuietBound G A B U W d r (i+1) j := by
  unfold QuietBound at prev
  have out : x ∉ A \ U := fun e => (mem_sdiff.mp e).2 hx
  rw [erase_cover,erase_eq_of_notMem out] at prev
  rw [one_mul] at pay
  exact prev.single (Nat.le_of_lt_succ more) m.floor rate (quiet_single G A B x)
    (card_le_card (quiet_subset G B (erase_subset _ _))) pay (erase_row G B (l.stable.sub hx))

theorem quiet_restore_batch (l : CoverSupply G a A U S P d r i)
    (t : Tight G A U f C) (h : CoverMatch G A U f)
    (prev : QuietBound G (A \ block C f) B (U \ C.image f) W d r (i-C.card) j) :
    QuietBound G A B U W d r i j := by
  have left := quiet_take G A B (block C f)
  rw [t.size h] at left
  unfold QuietBound
  rw [←split_cost G B (show block C f ⊆ A from paired_subset h t.sub)]
  exact QuietValue.batch prev l.floor (t.remain h) left
    (card_le_card (quiet_subset G B sdiff_subset)) (quiet_batch h t.sub B)

theorem quiet_step (an : Anchors F a b c A B)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (l : CoverSupply G a A U S P d r i) (m : CoverSupply G b B W T Q d r j)
    (rate : r ≤ d) (half : d ≤ 2*r) (more : (A \ U).card < i)
    (heavy : ¬ Window G B W U d r j) :
    ∃ A' U' S' P' i', A' ⊆ A ∧ i' < i ∧ CoverSupply G a A' U' S' P' d r i' ∧
      (QuietBound G A' B U' W d r i' j → QuietBound G A B U W d r i j) := by
  unfold Window Light at heavy
  push Not at heavy
  obtain ⟨x,hx,cost⟩ := heavy
  obtain ⟨_,color⟩ := an.binary crit le nar
  obtain ⟨f,h⟩ := l.stable.matching color
  rcases repair_or_tight h x with ⟨g,mate⟩ | ⟨C,t⟩
  · cases i with
    | zero => omega
    | succ i =>
      exact ⟨A.erase x,U.erase x,S.erase x,P,i,erase_subset _ _,Nat.lt_succ_self i,
        l.erase more half mate,quiet_restore_single l m rate more hx cost⟩
  · have cap := card_le_card t.sub
    have ne := card_pos.mpr t.nonempty
    exact ⟨A \ block C f,U \ C.image f,S \ C.image f,P \ C,i-C.card,
      sdiff_subset,by omega,t.trim h l rate,quiet_restore_batch l t h⟩

end Erdos917.Budget
