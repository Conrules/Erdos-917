import Erdos917.RootedTrim

/-!
# Deleting two directed sets of pairs in a neighborhood
-/

namespace Erdos917.Rooted
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} {F G : SimpleGraph V} {H : Finset V} {L : V → Finset V} {t : ℕ}

def bilateral (F : SimpleGraph V) (L : V → Finset V) : SimpleGraph V where
  Adj a y := F.Adj a y ∧ y ∈ L a ∧ a ∈ L y
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem bilateral_le (F : SimpleGraph V) (L : V → Finset V) : bilateral F L ≤ F :=
  fun _ _ h => h.1

theorem within_bilateral (F : SimpleGraph V) (H : Finset V) (L : V → Finset V) (a : V) :
    within (bilateral F L) H a ⊆ L a :=
  fun _ hy => (mem_within.mp hy).2.2.1

noncomputable def pairSum (F : SimpleGraph V) (H : Finset V) (f : V → V → ℝ) : ℝ :=
  ∑ a ∈ H, ∑ y ∈ within F H a, f a y

theorem pairSum_rev (F : SimpleGraph V) (H : Finset V) (f : V → V → ℝ) :
    pairSum F H (fun a y => f y a) = pairSum F H f := by
  simp only [pairSum,within,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun y _ => ?_
  rw [F.adj_comm y a]

noncomputable def omitted (L : V → Finset V) (a y : V) : ℝ :=
  if y ∉ L a then 1 else 0

theorem omitted_cost (h : ∀ a ∈ H, Trimmed (within F H a) (L a) t) :
    pairSum F H (omitted L) ≤ (H.card : ℝ)*t := by
  have one (a : V) (ha : a ∈ H) :
      (∑ y ∈ within F H a, omitted L a y) ≤ (t:ℝ) := by
    have eq : (within F H a).filter (fun y => y ∉ L a) = within F H a \ L a := by
      ext; simp
    unfold omitted
    rw [sum_boole,eq]
    exact Nat.cast_le.mpr (h a ha).2
  simpa only [pairSum,sum_const,nsmul_eq_mul] using sum_le_sum one

end Erdos917.Rooted
