import Erdos917.GradeSlots

/-!
# Heights and the missing columns of a representative
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} {P : I → Finset X} {Q : J → Finset Y}
  {N M : Y → Finset X} {k H t m n l h v : ℕ} {r : X → ℕ} {u w : Y → ℕ}
  [Fintype X] [Fintype Y] [Fintype I]
  {R : ∀ i, Slots (P i) r H k}

theorem times_in {x : X} (lim : r x ≤ H) :
    ∑ t ∈ range H, (if x ∈ window r t then 1 else 0) = r x := by
  have e : ((range H).filter fun t => x ∈ window r t) = range (r x) := by
    ext t
    simp only [mem_filter, mem_range, in_window]
    omega
  rw [← card_filter, e, card_range]

theorem windows_sum (lim : ∀ x, r x ≤ H) (M : Finset X) :
    (∑ t ∈ range H, (M ∩ window r t).card) = ∑ x ∈ M, r x := by
  have e (t : ℕ) : (M ∩ window r t).card =
      ∑ x ∈ M, if x ∈ window r t then 1 else 0 := by
    rw [← card_filter, filter_mem_eq_inter]
  simp only [e]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => times_in (lim x)

theorem windows_total (lim : ∀ x, r x ≤ H) :
    (∑ t ∈ range H, (window r t).card) = ∑ x, r x := by
  simpa only [univ_inter] using windows_sum lim univ

/-- A column contributes to this charge only if the representative misses it. -/
noncomputable def missedWeight (N : Y → Finset X) (u : Y → ℕ) (x : X) : ℕ :=
  ∑ y, if x ∈ N y then 0 else (u y)^2

/-- Active representatives that miss column y. -/
noncomputable def missedAt (N : Y → Finset X) (R : ∀ i, Slots (P i) r H k)
    (t : ℕ) (s : Fin k) (y : Y) : Finset I :=
  univ.filter fun i => ∃ x ∈ (R i).pick s, x ∈ window r t ∧ x ∉ N y

theorem slot_total (lim : ∀ x, r x ≤ H)
    {D : I → ℕ} (fee : ∀ i, ∀ x ∈ P i, r x * missedWeight N u x ≤ D i)
    (R : ∀ i, Slots (P i) r H k) (s : Fin k) (i : I) :
    (∑ t ∈ range H, ∑ y, if i ∈ missedAt N R t s y then (u y)^2 else 0) ≤ D i := by
  by_cases pos : ((R i).pick s).Nonempty
  · obtain ⟨x,hx⟩ := pos
    have e : (R i).pick s = {x} := by
      ext z
      exact ⟨fun hz => mem_singleton.mpr (card_le_one.mp ((R i).size s) z hz x hx),
        fun hz => (mem_singleton.mp hz).symm ▸ hx⟩
    refine le_trans ?_ (fee i x ((R i).sub s hx))
    have one (t : ℕ) (y : Y) :
        (if i ∈ missedAt N R t s y then (u y)^2 else 0) =
        (if x ∈ window r t then 1 else 0) * (if x ∈ N y then 0 else (u y)^2) := by
      by_cases ha : x ∈ window r t <;> by_cases hb : x ∈ N y <;>
        simp [missedAt, e, ha, hb]
    simp only [one, ← Finset.mul_sum, ← Finset.sum_mul, times_in (lim x)]
    exact le_rfl
  · simp [missedAt, not_nonempty_iff_eq_empty.mp pos]


end Erdos917.ColumnElim
