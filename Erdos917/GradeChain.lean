import Erdos917.GradeBase

/-!
# A finite filtration and its total rank cost
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y J D : Type*}
  [AddCommGroup D] [Module ℚ D] [FiniteDimensional ℚ D]

variable {L : ℕ} {a : X → D} {N : Finset X}

/-- Positions are added when the price per position increases.
At price one every position has entered the filtration. -/
structure Chain (L : ℕ) (a : X → D) (N : Finset X) where
  atLevel : ℕ → Finset X
  base : atLevel 0 = ∅
  step : ∀ i, Advances L (i+1) a N (atLevel i) (atLevel (i+1))
  top : atLevel L = N

theorem make_chain (L : ℕ) (pos : 0 < L) (a : X → D) (N : Finset X) :
    Nonempty (Chain L a N) := by
  let S := {R : Finset X // R ⊆ N}
  choose next hn ht using fun (i : ℕ) (R : S) => advance_exists L (i+1) a R.property
  let r : ℕ → S := Nat.rec ⟨∅, empty_subset _⟩
    (fun i R => ⟨next i R, (hn i R).2.1⟩)
  refine ⟨⟨fun i => (r i).val, rfl, fun i => hn i (r i), ?_⟩⟩
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [hi]
  exact ht i (r i) hi.le

variable (C : Chain L a N)

/-- The positions entering in step i, at price (i+1)/L. -/
noncomputable def Chain.band (i : ℕ) := C.atLevel (i+1) \ C.atLevel i

theorem Chain.best (i : ℕ) : Best L i a N (C.atLevel i) := by
  cases i with
  | zero =>
    rw [C.base]
    refine ⟨empty_subset _, fun T rt _ => ?_⟩
    simpa only [Nat.zero_mul, Nat.add_zero] using
      Nat.mul_le_mul_left L (finrank_mono (rows_mono (a := a) rt))
  | succ j => exact (C.step j).best

omit [FiniteDimensional ℚ D] in
theorem Chain.split (i : ℕ) :
    C.atLevel i ∪ C.band i = C.atLevel (i+1) := by
  exact union_sdiff_of_subset (C.step i).1

omit [FiniteDimensional ℚ D] in
theorem Chain.cards (i : ℕ) :
    (C.atLevel (i+1)).card = (C.atLevel i).card + (C.band i).card := by
  rw [Nat.add_comm (C.atLevel i).card]
  exact (card_sdiff_add_card_eq_card (C.step i).1).symm

omit [FiniteDimensional ℚ D] in
theorem Chain.band_sum (n : ℕ) :
    ∑ i ∈ range n, (C.band i).card = (C.atLevel n).card := by
  induction n with
  | zero => simp [C.base]
  | succ i ih => rw [sum_range_succ, ih, C.cards]

theorem Chain.bill_aux (n : ℕ) :
    ∑ i ∈ range n, (i+1) * (C.band i).card ≤
      L * finrank ℚ (rows a (C.atLevel n)) + (C.atLevel n).card := by
  induction n with
  | zero => simp
  | succ i ih =>
    have b := (C.best i).2 _ (C.step i).1 (C.step i).2.1
    rw [C.cards, Nat.mul_add] at b
    rw [sum_range_succ, C.cards, Nat.succ_mul]
    omega

theorem Chain.bill :
    ∑ i ∈ range L, (i+1) * (C.band i).card ≤ L * finrank ℚ (rows a N) + N.card := by
  have e := congrArg (fun S => finrank ℚ (rows a S)) C.top
  have b := C.bill_aux L
  rw [show finrank ℚ (rows a (C.atLevel L)) = finrank ℚ (rows a N) from e, C.top] at b
  exact b



end Erdos917.ColumnElim
