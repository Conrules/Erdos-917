import Erdos917.TollMissing

/-!
# Keeping the same certificate at every threshold on the left
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*}
  {P : I → Finset X} {Q : J → Finset Y}
  {N M : Y → Finset X} {k H t m n l h B H₁ L : ℕ}
  {r : X → ℕ} {u : Y → ℕ} {v w a : Y → X → ℕ} {z : J → ℕ} {d D : I → ℕ}

/-- Retain precisely those left witnesses with price greater than t. -/
def abovePrice (P : I → Finset X) (d : I → ℕ) (t : ℕ) (i : I) : Finset X :=
  if t < d i then P i else ∅

/-- The price requested at an entry may depend on both endpoints. -/
def aboveMarks (M : Y → Finset X) (a : Y → X → ℕ) (t : ℕ) (y : Y) : Finset X :=
  (M y).filter fun x => t < a y x

theorem private_above (p : PrivateBound (fun i => (P i : Set X)) n)
    (d : I → ℕ) (t : ℕ) :
    PrivateBound (fun i => (abovePrice P d t i : Set X)) n := by
  intro S h
  apply p
  intro x hx
  obtain ⟨i,hi,only⟩ := h x hx
  by_cases e : t < d i
  · refine ⟨i,by simpa only [abovePrice,if_pos e] using hi,?_⟩
    intro y hy hp
    exact only y hy (by simpa only [abovePrice,if_pos e] using hp)
  · simp [abovePrice,e] at hi

theorem threshold_fee [Fintype Y] (fee : ∀ i, ∀ x ∈ P i, r x * missedWeight N u x ≤ D i)
    (d : I → ℕ) (t : ℕ) :
    ∀ i, ∀ x ∈ abovePrice P d t i,
      r x * missedWeight N u x ≤ if t < d i then D i else 0 := by
  intro i x hx
  by_cases h : t < d i
  · rw [if_pos h]
    exact fee i x (by simpa only [abovePrice,if_pos h] using hx)
  · simp [abovePrice,h] at hx

theorem threshold_cert
    (cert : ∀ y, ∀ x ∈ M y, ∃ i j L Z, a y x ≤ d i ∧ (v y x)^2 ≤ z j ∧
      Cut N (P i) (Q j) y x L Z) (t : ℕ) :
    ∀ y, ∀ x ∈ aboveMarks M a t y, ∃ i j L Z, (v y x)^2 ≤ z j ∧
      Cut N (abovePrice P d t i) (Q j) y x L Z := by
  intro y x hx
  obtain ⟨m,h⟩ := mem_filter.mp hx
  obtain ⟨i,j,L,Z,b,e,c⟩ := cert y x m
  exact ⟨i,j,L,Z,e,by simpa only [abovePrice,if_pos (h.trans_le b)] using c⟩

theorem threshold_bound [Fintype X] [Fintype Y] [Fintype I] [Fintype J] (lim : ∀ x, r x ≤ H) (maxw : ∀ y x, w y x ≤ H₁)
    (cap : ∀ y x, (v y x)^2 ≤ B)
    (fee : ∀ i, ∀ x ∈ P i, r x * missedWeight N u x ≤ D i)
    (cert : ∀ y, ∀ x ∈ M y, ∃ i j L Z, a y x ≤ d i ∧ (v y x)^2 ≤ z j ∧
      Cut N (P i) (Q j) y x L Z)
    (p : PrivateBound (fun i => (P i : Set X)) n)
    (q : PrivateBound (fun j => (Q j : Set Y)) m)
    (hh : 1 ≤ h) (hl : 1 ≤ l) (k : ℕ)
    (slope : ∀ y, ∀ x ∈ M y, w y x + (u y)^2 + (v y x)^2*(l+1) ≤ 2*u y*v y x*l)
    (t : ℕ) :
    (h-1) * ((k-1) * (∑ y, ∑ x ∈ aboveMarks M a t y, r x * w y x)) ≤
      (h-1) * (H*(Fintype.card Y*((k-1)*(2*k*n)*H₁))) +
      k * ((h-1) * l * (∑ i, if t < d i then D i else 0) +
        tollRow l h m B (∑ j, z j) * (∑ x, r x)) := by
  exact priced_bridges lim maxw cap (D := fun i => if t < d i then D i else 0)
    (threshold_fee fee d t) (threshold_cert cert t) (private_above p d t) q hh hl k
    (fun y x hx => slope y x (mem_filter.mp hx).1)


end Erdos917.ColumnElim
