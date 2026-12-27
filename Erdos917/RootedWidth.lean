import Erdos917.RootedCross

/-!
# The largest private set in an arbitrary vertex set
-/

namespace Erdos917.Rooted
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {H S : Finset V} {m : ℕ} {y : V}

theorem trace_exists (G : SimpleGraph V) (S : Finset V) : ∃ m, TraceBound G S m :=
  ⟨S.card,fun _ sub _ => card_le_card sub⟩

noncomputable def width (G : SimpleGraph V) (S : Finset V) : ℕ :=
  Nat.find (trace_exists G S)

theorem width_bound (G : SimpleGraph V) (S : Finset V) : TraceBound G S (width G S) :=
  Nat.find_spec (trace_exists G S)

theorem width_le : width G S ≤ m ↔ TraceBound G S m := by
  constructor
  · intro le T sub p
    exact (width_bound G S T sub p).trans le
  exact Nat.find_min' (trace_exists G S)

theorem width_mono (G : SimpleGraph V) (sub : S ⊆ H) : width G S ≤ width G H :=
  width_le.mpr ((width_bound G H).mono sub)

theorem width_attained (G : SimpleGraph V) (S : Finset V) :
    ∃ T ⊆ S, Private (traces G id id) T ∧ T.card = width G S := by
  by_cases z : width G S = 0
  · exact ⟨∅,empty_subset _,by simp [Private],by simp [z]⟩
  have no : ¬ TraceBound G S (width G S-1) := by rw [← width_le]; omega
  unfold TraceBound at no
  push Not at no
  obtain ⟨T,sub,p,gt⟩ := no
  have b := width_bound G S T sub p
  exact ⟨T,sub,p,by omega⟩

noncomputable def scale (G : SimpleGraph V) (S : Finset V) : ℝ :=
  (width G S : ℝ)+2

theorem scale_pos (G : SimpleGraph V) (S : Finset V) : 0 < scale G S := by
  unfold scale
  positivity

theorem within_fixed (le : F ≤ G) (H : Finset V) (y : V) :
    within G (within F H y) y = within F H y := by
  ext u
  rw [mem_within]
  exact and_iff_left_of_imp fun hu => le (mem_within.mp hu).2

end Erdos917.Rooted
