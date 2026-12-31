import Erdos917.TollAligned
import Erdos917.TollSlots
import Erdos917.GradeCosts

/-!
# The cost of a fixed choice of representatives
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} {P : I → Finset X} {Q : J → Finset Y}
  {N M : Y → Finset X} {k H t m n l h B H₁ : ℕ} {r : X → ℕ} {u : Y → ℕ} {v w : Y → X → ℕ} {z : J → ℕ}
  [Fintype X] [Fintype Y] [Fintype I]
  {R : ∀ i, Slots (P i) r H k}
  [Fintype J]

omit [Fintype X] [Fintype Y] [Fintype J] [Fintype I] in
theorem slice_weight {S A : Finset X} (sub : A ⊆ S) (f : X → ℕ) :
    (∑ x ∈ sliceRows S A, f x.val) = ∑ x ∈ A, f x := by
  apply sum_bij (fun x _ => x.val)
  · exact fun _ h => slice_mem.mp h
  · exact fun _ _ _ _ e => Subtype.ext e
  · exact fun x hx => ⟨⟨x,sub hx⟩,slice_mem.mpr hx,rfl⟩
  · exact fun _ _ => rfl

theorem paid_charge (cap : ∀ y x, v y x ≤ B)
    (R : ∀ i, Slots (P i) r H k) (N : Y → Finset X) (t : ℕ) (s : Fin k)
    (p : PrivateBound (fun j => (Q j : Set Y)) m) (hh : 1 ≤ h) (hl : 1 ≤ l)
    (slope : ∀ y, ∀ x ∈ M y, ∀ i < l, w y x ≤ (u y)^2*i + v y x*price l i)
    (z : J → ℕ) :
    (h-1) * (∑ y, ∑ x ∈ paid v z Q N M R t s y, w y x) ≤
      (h-1) * l * (∑ y, (u y)^2 * (missedAt N R t s y).card) +
      tollRow l h m B (∑ j, z j) * (window r t).card := by
  let S := window r t
  let A := paid v z Q N M R t s
  have view : ∀ y, ∀ x ∈ sliceRows S (A y), ∃ i j L Z, v y x.val ≤ z j ∧
      Cut (fun b => sliceRows S (N b)) (sliceRows S (P i)) (Q j) y x L Z ∧
        Aligned (missedAt N R t s) (Q j) i Z := by
    intro y x hx
    obtain ⟨i,j,L,Z,vz,cut,pick⟩ := (mem_paid.mp (slice_mem.mp hx)).2
    exact ⟨i,j,_,Z,vz,cut.slice,slot_align s cut pick⟩
  have same (y : Y) : (∑ x ∈ sliceRows S (A y), w y x.val) = ∑ x ∈ A y, w y x :=
    slice_weight (fun _ hx => (mem_inter.mp (mem_paid.mp hx).1).2) _
  have b := toll_aligned (fun y (x : S) => cap y x.val) view p hh hl
    (w := fun y x => w y x.val) (u := u)
    (fun y x hx => slope y x.val (mem_inter.mp (mem_paid.mp (slice_mem.mp hx)).1).1)
  simp only [same, Fintype.card_coe] at b
  exact b

theorem paid_sum (lim : ∀ x, r x ≤ H) (cap : ∀ y x, v y x ≤ B)
    {D : I → ℕ} (fee : ∀ i, ∀ x ∈ P i, r x * missedWeight N u x ≤ D i)
    (R : ∀ i, Slots (P i) r H k) (s : Fin k)
    (p : PrivateBound (fun j => (Q j : Set Y)) m) (hh : 1 ≤ h) (hl : 1 ≤ l)
    (slope : ∀ y, ∀ x ∈ M y, ∀ i < l, w y x ≤ (u y)^2*i + v y x*price l i)
    (z : J → ℕ) :
    (h-1) * (∑ t ∈ range H, ∑ y, ∑ x ∈ paid v z Q N M R t s y, w y x) ≤
      (h-1) * l * (∑ i, D i) + tollRow l h m B (∑ j, z j) * (∑ x, r x) := by
  have b := sum_le_sum (s := range H) fun t _ => paid_charge cap R N t s p hh hl slope z
  rw [← Finset.mul_sum, sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum _ _ (tollRow l h m B _), windows_total lim] at b
  exact b.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (missed_sum lim fee R s)) _)


end Erdos917.ColumnElim
