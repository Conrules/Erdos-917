import Erdos917.ProfileGeodesic

/-!
# Alternation along the path after deleting a core edge
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L T : Finset V} {u v x y z p b : V}
  {r k d i j ℓ : ℕ} {q β : ℝ} {w : ℕ → V} {f : V → Fin 5}

theorem palette_diff (c : Dye G x b r f)
    (uv : G.Adj u v) (hu : f u = 1 ∨ f u = 2) : f u ≠ f v := by
  intro eq
  have h : f u ≠ f x := by rw [c.first]; omega
  rcases Sym2.eq_iff.mp (c.proper uv eq) with a|a
  · exact h (congrArg f a.1)
  · exact h (eq.trans (congrArg f a.2))

/-- The two ends of an odd path cannot both see a common vertex when
all these vertices use only the two principal colors. -/
theorem ShorePath.alternating (a : ShorePath G B C y z ℓ w)
    (s : Parts G A B C O q β r) (c : Dye G x b r f)
    (yp : G.Adj y p) (zp : G.Adj z p) (hp : f p = 1 ∨ f p = 2)
    (all : ∀ i ≤ ℓ, f (w i) = 1 ∨ f (w i) = 2) : False := by
  have rule : ∀ i ≤ ℓ, f (w i) = f p ↔ i%2 = 1 := by
    intro i hi
    induction i with
    | zero =>
      have no := palette_diff c (show G.Adj (w 0) p by rw [a.first]; exact yp) (all 0 hi)
      omega
    | succ i ih =>
      have le : i ≤ ℓ := by omega
      have := ih le
      have := all i le
      have := all (i+1) hi
      have := palette_diff c (a.step i hi) (all i le)
      omega
  have same := (rule ℓ le_rfl).mpr (a.odd s)
  exact palette_diff c (show G.Adj (w ℓ) p by rw [a.last]; exact zp) (all ℓ le_rfl) same

/-- A row sees p and all positions except possibly position i.
If the test also controls i using the other endpoint, it is impossible. -/
theorem ShorePath.one_exception (a : ShorePath G B C y z ℓ w)
    (s : Parts G A B C O q β r) (c : Dye G x b r f)
    (yp : G.Adj y p) (zp : G.Adj z p) (xp : G.Adj x p)
    (nearby : ∀ j ≤ ℓ, j ≠ i → G.Adj x (w j))
    (tests : ∀ v ∈ insert p ((range (ℓ+1)).image w), Follows G x b f v)
    (hi : f (w i) = 2) : False := by
  apply a.alternating s c yp zp ((tests p (mem_insert_self _ _)).1 xp.symm)
  intro j hj
  by_cases eq : j = i
  · exact .inr (eq.symm ▸ hi)
  · have hj' := mem_image_of_mem w (mem_range.mpr (Nat.lt_succ_of_le hj))
    exact (tests _ (mem_insert_of_mem hj')).1 (nearby j hj eq).symm

end Erdos917.Profile
