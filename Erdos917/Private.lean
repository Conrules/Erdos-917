import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# Small traces and private neighbors

The selection argument is deterministic. A family of small sets rooted
at their own elements contains a large subset of pairwise private roots.
-/

namespace Erdos917
open Finset
open scoped Classical

variable {X I : Type*}

/-- In a private set, each point has its own witness meeting it alone. -/
def Private (P : I → Set X) (S : Finset X) : Prop :=
  ∀ x ∈ S, ∃ i, x ∈ P i ∧ ∀ y ∈ S, y ∈ P i → y = x

/-- A uniform bound on the size of a private set. -/
def PrivateBound (P : I → Set X) (μ : ℕ) : Prop :=
  ∀ S : Finset X, Private P S → S.card ≤ μ

/-- The elements of a finite set that belong to a short trace. -/
noncomputable def short (P : I → Set X) (S : Finset X) (k : ℕ) : Finset X :=
  S.filter fun x => ∃ i, x ∈ P i ∧ (S.filter (· ∈ P i)).card < k

private theorem few_incoming (B : Finset X) (hb : B.Nonempty)
    (R : X → Set X) (k : ℕ)
    (h : ∀ x ∈ B, (B.filter (· ∈ R x)).card ≤ k) :
    ∃ x ∈ B, (B.filter fun y => x ∈ R y).card ≤ k := by
  have total : (∑ x ∈ B, (B.filter fun y => x ∈ R y).card) =
      ∑ y ∈ B, (B.filter (· ∈ R y)).card := by
    have count (f : X → Prop) [DecidablePred f] :
        (B.filter f).card = ∑ y ∈ B, if f y then 1 else 0 := by simp
    simp only [count]
    rw [sum_comm]
  have le : (∑ x ∈ B, (B.filter fun y => x ∈ R y).card) ≤ ∑ _x ∈ B, k :=
    total.le.trans (sum_le_sum h)
  exact exists_le_of_sum_le hb le

/-- The roots have at most `k` outgoing incidences each, including
the loop at the root itself. Remove one root and its in- and out-neighbors
at a time. The union has size at most `2*k`. -/
theorem privateSelection (R : X → Set X) (k : ℕ) (B : Finset X)
    (h : ∀ x ∈ B, x ∈ R x ∧ (B.filter (· ∈ R x)).card ≤ k) :
    ∃ T ⊆ B, (∀ x ∈ T, ∀ y ∈ T, y ∈ R x → y = x) ∧ B.card ≤ 2 * k * T.card := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases hb : B.Nonempty
    · have small (x : X) (hx : x ∈ B) : (B.filter (· ∈ R x)).card ≤ k := (h x hx).2
      obtain ⟨x,hx,hin⟩ := few_incoming B hb R k small
      let D := (B.filter (· ∈ R x)) ∪ (B.filter fun y => x ∈ R y)
      have hd : D.card ≤ 2 * k :=
        (card_union_le _ _).trans ((Nat.add_le_add (small x hx) hin).trans_eq
          (two_mul k).symm)
      have root : x ∈ D := mem_union_left _ (mem_filter.mpr
        ⟨hx, (h x hx).1⟩)
      have ss : B \ D ⊂ B := ⟨sdiff_subset, fun h' => (mem_sdiff.mp (h' hx)).2 root⟩
      have rest (y : X) (hy : y ∈ B \ D) :
          y ∈ R y ∧ ((B \ D).filter (· ∈ R y)).card ≤ k := by
        obtain ⟨hi, hcard⟩ := h y (mem_sdiff.mp hy).1
        exact ⟨hi, (card_le_card (filter_subset_filter _ sdiff_subset)).trans hcard⟩
      obtain ⟨T, hT, hpriv, hcard⟩ := ih _ ss rest
      have ht (y : X) (hy : y ∈ T) : y ∈ B ∧ y ∉ D := mem_sdiff.mp (hT hy)
      have xn : x ∉ T := fun h' => (ht x h').2 root
      refine ⟨insert x T, insert_subset hx (hT.trans sdiff_subset), ?_, ?_⟩
      · intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · intro z hz hit
          rcases mem_insert.mp hz with hz | hz
          · exact hz
          · exact ((ht z hz).2 (mem_union_left _ (mem_filter.mpr
              ⟨(ht z hz).1, hit⟩))).elim
        · have hyT := hy
          have hyB := (ht y hyT).1
          intro z hz hit
          rcases mem_insert.mp hz with rfl | hz
          · exact ((ht y hyT).2 (mem_union_right _ (mem_filter.mpr
              ⟨hyB, hit⟩))).elim
          · exact hpriv y hyT z hz hit
      · rw [card_insert_of_notMem xn, Nat.mul_succ]
        exact card_le_card_sdiff_add_card.trans (Nat.add_le_add hcard hd)
    · refine ⟨∅, empty_subset _, ?_, ?_⟩
      · simp
      · simp [not_nonempty_iff_eq_empty.mp hb]

/-- Only a controlled number of vertices can occur in any trace of
size below `k`, regardless of how many different traces are present. -/
theorem PrivateBound.short_card {P : I → Set X} {μ : ℕ} (h : PrivateBound P μ)
    (S : Finset X) (k : ℕ) : (short P S k).card ≤ 2 * k * μ := by
  let B := short P S k
  have hb (x : X) (hx : x ∈ B) :
      ∃ i, x ∈ P i ∧ (S.filter (· ∈ P i)).card < k := (mem_filter.mp hx).2
  choose w hw using hb
  let R (x : X) : Set X := if hx : x ∈ B then P (w x hx) else ∅
  have hs : B ⊆ S := filter_subset _ _
  have small (x : X) (hx : x ∈ B) : x ∈ R x ∧ (B.filter (· ∈ R x)).card ≤ k := by
    simp only [R, dif_pos hx]
    exact ⟨(hw x hx).1, (card_le_card (filter_subset_filter _ hs)).trans (hw x hx).2.le⟩
  obtain ⟨T,hT,hp,hc⟩ := privateSelection R k B small
  have ht : Private P T := by
    intro x hx
    refine ⟨w x (hT hx), (hw x (hT hx)).1, ?_⟩
    intro y hy hxy
    exact hp x hx y hy (by simpa only [R, dif_pos (hT hx)] using hxy)
  exact hc.trans (Nat.mul_le_mul_left _ (h T ht))

end Erdos917
