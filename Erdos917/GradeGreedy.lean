import Erdos917.ColumnStep

/-!
# Choosing the next column so few marks appear in new rows
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y : Type*} {P : Finset Y} {R A : Y → Finset X} {K : Finset X} {h : ℕ}

/-- A marked row still unseen has at least h occurrences among
the remaining columns. -/
def Often (P : Finset Y) (R A : Y → Finset X) (K : Finset X) (h : ℕ) : Prop :=
  ∀ w ∈ P, ∀ x ∈ A w, x ∉ K → h ≤ (P.filter fun y => x ∈ R y).card

theorem Often.erase (good : Often P R A K h) (y : Y) :
    Often (P.erase y) R A (K ∪ R y) h := by
  intro w hw x hx hn
  have kn : x ∉ K := fun ht => hn (mem_union_left _ ht)
  have n : x ∉ R y := fun ht => hn (mem_union_right _ ht)
  apply (good w (mem_of_mem_erase hw) x hx kn).trans
  apply card_le_card
  intro z hz
  have a := mem_filter.mp hz
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => n (e ▸ a.2), a.1⟩, a.2⟩

theorem Often.cover (good : Often P R A K h) (w : Y) (hw : w ∈ P) :
    h * (A w \ K).card ≤ ∑ y ∈ P, ((A w \ K) ∩ R y).card := by
  have hit (x : X) (hx : x ∈ A w \ K) :
      h ≤ (P.filter fun y => x ∈ R y).card :=
    good w hw x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
  have le := sum_le_sum hit
  rw [sum_const, smul_eq_mul, Nat.mul_comm] at le
  apply le.trans
  have eq (f : Y → Prop) [DecidablePred f] :
      (P.filter f).card = ∑ y ∈ P, if f y then 1 else 0 := by simp
  simp only [eq]
  rw [sum_comm]
  exact sum_le_sum fun y _ => by simp

theorem Often.greedy (good : Often P R A K h) (non : P.Nonempty) :
    ∃ y ∈ P, h * (A y \ K).card +
      (∑ w ∈ P.erase y, (A w \ (K ∪ R y)).card) ≤ ∑ w ∈ P, (A w \ K).card := by
  have all := sum_le_sum (s := P) fun w hw => good.cover w hw
  rw [sum_comm (s := P) (t := P)] at all
  obtain ⟨y, hy, ey⟩ := exists_le_of_sum_le non all
  refine ⟨y, hy, ?_⟩
  have ext := sum_le_sum_of_subset (f := fun w => (A w \ (K ∪ R y)).card)
    (erase_subset y P)
  apply (Nat.add_le_add ey ext).trans
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro w _
  have key : A w \ (K ∪ R y) = (A w \ K) \ R y := sdiff_sdiff_left.symm
  rw [key]
  exact (card_inter_add_card_sdiff _ _).le


end Erdos917.ColumnElim
