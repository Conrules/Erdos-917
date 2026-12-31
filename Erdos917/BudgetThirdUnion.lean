import Erdos917.BudgetJointUnion

/-!
# Testing a fixed matching link against every eligible third vertex
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q C : Finset V} {d r i j : ℕ} {f g : V → V}
    {D Y : Finset V} {L R : V → V} {z u v : V}

structure Links (G F : SimpleGraph V) (a b c : V) (A D C : Finset V)
    (R : V → V) : Prop where
  triangle : Anchors F a b c A (↑(∅ : Finset V) : Set V)
  miss : ∀ x ∈ A, ¬G.Adj a x
  away : ∀ y ∈ D, y ≠ b ∧ y ≠ c
  center : ∀ y ∈ D, G.Adj a y
  right : ∀ y ∈ D, G.Adj a (R y) ∧ F.Adj b (R y) ∧ G.Adj y (R y)
  off : ∀ y ∈ D, R y ∉ D
  other : ∀ z ∈ C, G.Adj a z ∧ G.Adj c z ∧ z ≠ b ∧ z ∉ D

theorem Links.shared (h : Links G F a b c A D C R) (le : F ≤ G) (hz : z ∈ C) :
    Shared G F a b c A (D.filter fun y => F.Adj y z) (fun _ => z) R := by
  obtain ⟨az,cz,zb,out⟩ := h.other _ hz
  refine ⟨h.triangle,h.miss,fun _ m => h.away _ (mem_filter.mp m).1,
    fun _ m => h.center _ (mem_filter.mp m).1,?_,
    fun _ m => h.right _ (mem_filter.mp m).1,fun _ _ => zb,?_⟩
  · exact fun _ m => ⟨az,cz,le (mem_filter.mp m).2⟩
  exact fun _ m => ⟨fun bad => out (mem_filter.mp bad).1,
    fun bad => h.off _ (mem_filter.mp m).1 (mem_filter.mp bad).1⟩

variable [Fintype V]

theorem Links.fixed (h : Links G F a b c A D C R)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (stable : MaxStable G A U) (adm : Admissible G a A U 1 1 i) (hz : z ∈ C) :
    (∑ y ∈ D, if F.Adj y z then
      (jointly F A y z (R y)).card+i-A.card else 0) ≤ i-(A \ U).card := by
  rw [←sum_filter]
  exact (h.shared le hz).union_deficit crit le nar stable adm

theorem Links.weighted (h : Links G F a b c A D C R)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (stable : MaxStable G A U) (adm : Admissible G a A U 1 1 i)
    {w : V → V → ℕ} {M : ℕ} (cap : ∀ y ∈ D, ∀ z ∈ C, w y z ≤ M)
    (seen : ∀ y ∈ D, ∀ z ∈ C, 0 < w y z → F.Adj y z) :
    (∑ y ∈ D, ∑ z ∈ C, w y z*((jointly F A y z (R y)).card+i)) ≤
      (∑ y ∈ D, ∑ z ∈ C, w y z*A.card) + C.card*(M*(i-(A \ U).card)) := by
  have step (z) (hz : z ∈ C) :
      (∑ y ∈ D, w y z*((jointly F A y z (R y)).card+i)) ≤
        (∑ y ∈ D, w y z*A.card) + M*(i-(A \ U).card) := by
    have main := Nat.mul_le_mul_left M (h.fixed crit le nar stable adm hz)
    rw [Finset.mul_sum] at main
    refine le_trans ?_ (Nat.add_le_add_left main _)
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro y hy
    split
    · let n := (jointly F A y z (R y)).card+i
      have a : n ≤ A.card+(n-A.card) := by omega
      have b := Nat.mul_le_mul_left (w y z) a
      have right : w y z*n ≤ w y z*A.card+w y z*(n-A.card) := by
        rw [←Nat.mul_add]
        exact b
      exact right.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (cap y hy z hz)) _)
    · rename_i no
      have zero : w y z = 0 := Nat.eq_zero_of_not_pos (fun pos => no (seen y hy z hz pos))
      simp [zero]
  have val := sum_le_sum step
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_comm (s := C) (t := D),
    sum_comm (s := C) (t := D)] at val
  exact val

end Erdos917.Budget
