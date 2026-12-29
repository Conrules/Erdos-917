import Erdos917.CubeSharp

/-!
# Moving a center to put a specified point on the outer sphere
-/

namespace Erdos917.TraceFit.Cube
open Finset
open scoped Classical

variable {D : Type*} [Fintype D] {k : ℕ} {f : ℕ → ℚ}

noncomputable def diff (u v : D → ℚ) : Finset D := univ.filter fun i => u i ≠ v i

noncomputable def dist (u v : D → ℚ) := (diff u v).card

theorem triangle (u v w : D → ℚ) : dist u w ≤ dist u v + dist v w := by
  have sub : diff u w ⊆ diff u v ∪ diff v w := by
    intro i hi
    simp only [diff,mem_filter,mem_univ,true_and,mem_union] at hi ⊢
    exact or_iff_not_imp_left.mpr fun h e => hi ((not_not.mp h).trans e)
  exact (card_le_card sub).trans (card_union_le _ _)

theorem distance {u v : D → ℚ} (hu : Signs u) (hv : Signs v) :
    (negs fun i => u i*v i).card = dist u v := by
  unfold dist
  congr 1
  ext i
  simp only [mem_filter,negs,diff,mem_univ,true_and]
  rcases hu i with e|e <;> rcases hv i with f|f <;> norm_num [e,f]

theorem can_move {S : Finset D} {L : ℕ} (hd : k ≤ Fintype.card D)
    (hl : 2*k ≤ L) (hs : S.card ≤ L) :
    ∃ R : Finset D, R.card = k ∧
      ((R ⊆ S ∧ (S \ R).card + k ≤ L) ∨ (S ⊆ R ∧ (R \ S).card + k ≤ L)) := by
  rcases le_total k S.card with e | e
  · obtain ⟨R,sub,r⟩ := exists_subset_card_eq e
    exact ⟨R,r,.inl ⟨sub,by rw [card_sdiff_of_subset sub,r]; omega⟩⟩
  obtain ⟨R,sub,r⟩ := exists_superset_card_eq e hd
  exact ⟨R,r,.inr ⟨sub,by rw [card_sdiff_of_subset sub,r]; omega⟩⟩

theorem move {u v : D → ℚ} {L : ℕ} (hu : Signs u) (hv : Signs v)
    (hd : k ≤ Fintype.card D) (hl : 2*k ≤ L) (hx : dist u v ≤ L) :
    ∃ w, Signs w ∧ dist w v = k ∧ dist u w + k ≤ L := by
  obtain ⟨R,r,sub⟩ := can_move (S:=diff u v) hd hl hx
  let w (i : D) := if i ∈ R then -v i else v i
  have flip (i : D) (ne : u i ≠ v i) : u i = -v i := by
    rcases hu i with e|e <;> rcases hv i with f|f
    all_goals first | exact (ne (e.trans f.symm)).elim | norm_num [e,f]
  refine ⟨w,?_,?_,?_⟩
  · intro i
    unfold w
    split <;> rcases hv i with e|e <;> norm_num [e]
  · have eq : diff w v = R := by
      ext i
      by_cases hi : i ∈ R <;> rcases hv i with e|e <;> norm_num [diff,w,hi,e]
    exact (congrArg card eq).trans r
  have aux (i : D) (hi : i ∈ diff u w) : (i ∈ diff u v ↔ i ∉ R) := by
    have h := (mem_filter.mp hi).2
    by_cases hr : i ∈ R
    · rw [iff_false_intro (not_not.mpr hr),iff_false]
      exact fun q => h (by simp [w,hr,flip i (mem_filter.mp q).2])
    simp [diff,hr]
    simpa [w,hr] using h
  rcases sub with ⟨s,b⟩|⟨s,b⟩
  · refine le_trans (Nat.add_le_add_right (card_le_card ?_) k) b
    intro i hi
    have nr : i ∉ R := fun a => (aux i hi).mp (s a) a
    exact mem_sdiff.mpr ⟨(aux i hi).mpr nr,nr⟩
  refine le_trans (Nat.add_le_add_right (card_le_card ?_) k) b
  intro i hi
  have nd : i ∉ diff u v := fun a => (aux i hi).mp a (s a)
  exact mem_sdiff.mpr ⟨Classical.byContradiction fun nr => nd ((aux i hi).mpr nr),nd⟩


end Erdos917.TraceFit.Cube
