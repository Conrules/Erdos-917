import Mathlib.Data.Fintype.Fin

/-!
# A path which tests a disjunction

Each probe has an associated false color different from 0 and 3.
Between two consecutive states is a link adjacent to the probe.
The states are colored 0 or 3, and the link has those two colors and
the false color available. A false probe forces the consecutive states
to agree. Opposite prescribed colors at the two ends therefore test
whether at least one probe is true.
-/

namespace Erdos917.PathTest
open scoped Classical

variable {n : ℕ}

/-- The list constraints and edges of a path with `n` probes.
The functions `u` and `v` color the states and the links. -/
structure Valid (f p : Fin n → Fin 5) (u : Fin (n+1) → Fin 5) (v : Fin n → Fin 5) : Prop where
  start : u 0 = 0
  finish : u (Fin.last n) = 3
  states : ∀ i, u i = 0 ∨ u i = 3
  links : ∀ i, v i = 0 ∨ v i = 3 ∨ v i = f i
  left : ∀ i, v i ≠ u i.castSucc
  right : ∀ i, v i ≠ u i.succ
  probe : ∀ i, v i ≠ p i

variable {f p : Fin n → Fin 5} {u : Fin (n+1) → Fin 5} {v : Fin n → Fin 5}

theorem Valid.someTrue (h : Valid f p u v) : ∃ i, p i ≠ f i := by
  by_contra! hall
  have all (j : Fin (n+1)) : u j = 0 := by
    induction j using Fin.induction with
    | zero => exact h.start
    | succ i ih =>
      rcases h.states i.succ with h0 | h3
      · exact h0
      rcases h.links i with e | e | e
      · exact (h.left i (e.trans ih.symm)).elim
      · exact (h.right i (e.trans h3.symm)).elim
      · exact (h.probe i (e.trans (hall i).symm)).elim
  exact (by decide : (0 : Fin 5) ≠ 3) ((all _).symm.trans h.finish)

/-- A state changes to color 3 when the first true probe has been passed. -/
noncomputable def state (f p : Fin n → Fin 5) (j : Fin (n+1)) : Fin 5 :=
  if ∃ i : Fin n, i.val < j.val ∧ p i ≠ f i then 3 else 0

noncomputable def link (f p : Fin n → Fin 5) (i : Fin n) : Fin 5 :=
  if p i = f i then (if state f p i.castSucc = 0 then 3 else 0) else f i

theorem state_colors (f p : Fin n → Fin 5) (j : Fin (n+1)) :
    state f p j = 0 ∨ state f p j = 3 := by
  unfold state
  split <;> simp

theorem state_unchanged (i : Fin n) (h : p i = f i) :
    state f p i.succ = state f p i.castSucc := by
  have eq : (∃ j : Fin n, j.val < i.succ.val ∧ p j ≠ f j) ↔
      ∃ j : Fin n, j.val < i.castSucc.val ∧ p j ≠ f j := by
    constructor
    · rintro ⟨j,hj,ne⟩
      have ji : j.val ≠ i.val := fun e => ne ((Fin.ext e : j = i).symm ▸ h)
      exact ⟨j,by simp only [Fin.val_succ, Fin.val_castSucc] at *; omega,ne⟩
    · rintro ⟨j,hj,ne⟩
      exact ⟨j,by simp only [Fin.val_succ, Fin.val_castSucc] at *; omega,ne⟩
  simp only [state,eq]

/-- The explicit extension works with any number of true probes. -/
theorem extend (hf : ∀ i, f i ≠ 0 ∧ f i ≠ 3) (hit : ∃ i, p i ≠ f i) :
    Valid f p (state f p) (link f p) := by
  have left (i : Fin n) : link f p i ≠ state f p i.castSucc := by
    by_cases he : p i = f i
    · rcases state_colors f p i.castSucc with h | h <;> simp [link, he, h]
    · rw [link, if_neg he]
      exact fun h => (state_colors f p i.castSucc).elim
        (fun e => (hf i).1 (h.trans e)) (fun e => (hf i).2 (h.trans e))
  refine ⟨?_,?_,state_colors f p,?_,left,?_,?_⟩
  · simp [state]
  · obtain ⟨i,hi⟩ := hit
    exact if_pos ⟨i,i.isLt,hi⟩
  · intro i
    unfold link
    split_ifs <;> simp
  · intro i
    by_cases he : p i = f i
    · rw [state_unchanged i he]
      exact left i
    rw [link, if_neg he]
    exact fun h => (state_colors f p i.succ).elim
      (fun e => (hf i).1 (h.trans e)) (fun e => (hf i).2 (h.trans e))
  · intro i
    by_cases he : p i = f i
    · rw [link, if_pos he, he]
      split
      · exact (hf i).2.symm
      · exact (hf i).1.symm
    rw [link, if_neg he]
    exact Ne.symm he

end Erdos917.PathTest
