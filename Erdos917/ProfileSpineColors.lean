import Erdos917.ProfileSpineVisits

/-!
# Closing an even path with two more points
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L T : Finset V} {u v x y z p b : V}
  {r k d i j ℓ t h n : ℕ} {q β : ℝ} {w : ℕ → V} {f : V → Fin 5}

/-- The full list of positions before returning to p. -/
def extendLine (w : ℕ → V) (ℓ : ℕ) (z : V) (i : ℕ) := if i ≤ ℓ then w i else z

noncomputable def fixedList (w : ℕ → V) (ℓ : ℕ) (p : V) : Finset V :=
  insert p ((range (ℓ+1)).image w)

theorem fixedList_size (w : ℕ → V) (ℓ : ℕ) (p : V) :
    (fixedList w ℓ p).card ≤ ℓ+2 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right
    (card_image_le.trans (card_range _).le) 1)

theorem fixedList_mem (w : ℕ → V) (p : V) (hi : i ≤ ℓ) :
    w i ∈ fixedList w ℓ p :=
  mem_insert_of_mem (mem_image_of_mem w (mem_range.mpr (Nat.lt_succ_of_le hi)))

theorem Spine.list_sub (a : Spine G B C y b ℓ w) (s : Probe G A B C O R q β r d)
    (pr : p ∈ R) : fixedList w ℓ p ⊆ R := by
  refine insert_subset_iff.mpr ⟨pr,?_⟩
  intro u um
  obtain ⟨i,_,rfl⟩ := mem_image.mp um
  exact s.keepT (a.inside i)

theorem Spine.long_sub (a : Spine G B C y b ℓ w) (s : Probe G A B C O R q β r d)
    (pr : p ∈ R) (zc : z ∈ C) :
    fixedList (extendLine w ℓ z) (ℓ+1) p ⊆ R := by
  refine insert_subset_iff.mpr ⟨pr,?_⟩
  intro u um
  obtain ⟨i,_,rfl⟩ := mem_image.mp um
  unfold extendLine
  split
  · exact s.keepT (a.inside _)
  · exact s.swap.in_B zc

theorem Spine.ends_same (a : Spine G B C y b ℓ w) (s : Parts G A B C O q β r)
    (c : Dye G x v r f) (all : ∀ i ≤ ℓ, f (w i) = 1 ∨ f (w i) = 2) :
    f y = f b := by
  have rule : ∀ i ≤ ℓ, f (w i) = f (w 0) ↔ i%2 = 0 := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have le : i ≤ ℓ := by omega
      have := ih le
      have := all 0 (Nat.zero_le _)
      have := all i le
      have := all (i+1) hi
      have := palette_diff c (a.step i hi) (all i le)
      omega
  rw [← a.first,← a.last]
  exact ((rule ℓ le_rfl).mpr (a.even s)).symm

theorem Spine.no_cycle (a : Spine G B C y b ℓ w) (s : Parts G A B C O q β r)
    (c : Dye G x v r f) (yp : G.Adj y p) (zp : G.Adj z p) (zb : G.Adj z b)
    (hp : f p = 1 ∨ f p = 2)
    (all : ∀ i ≤ ℓ+1, f (extendLine w ℓ z i) = 1 ∨ f (extendLine w ℓ z i) = 2) :
    False := by
  have both (i : ℕ) (hi : i ≤ ℓ) : f (w i) = 1 ∨ f (w i) = 2 := by
    simpa only [extendLine,if_pos hi] using all i (by omega)
  have hz : f z = 1 ∨ f z = 2 := by
    simpa only [extendLine,if_neg (by omega : ¬ℓ+1 ≤ ℓ)] using all (ℓ+1) le_rfl
  have hy := both 0 (Nat.zero_le _)
  rw [a.first] at hy
  have := a.ends_same s c both
  have := palette_diff c yp hy
  have := palette_diff c zp hz
  have := palette_diff c zb hz
  omega

end Erdos917.Profile
