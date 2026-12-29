import Erdos917.CubeUnion
import Erdos917.FitLocalCount

/-!
# Character rows in a disjoint sum of Hamming cubes
-/

namespace Erdos917.TraceFit.Cube
open Finset
open scoped Classical

variable {D : Type*} [Fintype D] {k : ℕ} {f : ℕ → ℚ}

open SimpleGraph

variable {V I C : Type*} [Fintype I] [Fintype C] {G : SimpleGraph V}
    {X Y : Finset V} {P Q : V → V → Prop} {L R : ℕ}
    {z : C → V} {block : C → I} {σ : C → D → ℚ} {p x : V} {c : C}

/-- Each occurrence belongs to one block. Columns within a block can
be omitted or repeated, even if the vertex set has a different size. -/
noncomputable def blockRows (A : Finset ℕ) (block : C → I) (σ : C → D → ℚ) :
    I × ↥(tail D A) → C → ℚ :=
  fun r c => if r.1 = block c then char (σ c) r.2.val else 0

omit [Fintype C] in
theorem block_value (A : Finset ℕ) (block : C → I) (σ : C → D → ℚ)
    (i : I) (a : Finset D → ℚ) (b : C) :
    value (blockRows A block σ) (fun r => if r.1 = i then a r.2.val else 0) b =
      if i = block b then ∑ s ∈ tail D A, a s * char (σ b) s else 0 := by
  rw [value,Fintype.sum_prod_type]
  rw [sum_eq_single i]
  · by_cases h : i = block b
    · simp only [blockRows,ite_true,h]
      exact sum_attach (tail D A) (fun s => a s * char (σ b) s)
    simp [blockRows,h]
  · intro j _ ne
    simp [ne]
  simp

omit [Fintype C] in
theorem block_read {A : Finset ℕ} (zc : z c = x)
    (a : Finset D → ℚ) (diag : (∑ s ∈ tail D A, a s * char (σ c) s) ≠ 0)
    (off : ∀ b, block c = block b → z b ∈ X →
      (∑ s ∈ tail D A, a s * char (σ b) s) ≠ 0 →
        G.Adj p (z b) ∧ (z b = x → b = c)) :
    Readable G X z (blockRows A block σ) p x c := by
  let W := blockRows A block σ
  let w := fun r : I × ↥(tail D A) => if r.1 = block c then a r.2.val else 0
  have ne : value W w c ≠ 0 := by
    unfold W w
    rwa [block_value,if_pos rfl]
  let g := fun r => (value W w c)⁻¹ * w r
  have eval (b) : value W g b = (value W w c)⁻¹ * value W w b := by
    simp only [g,value,mul_sum,mul_assoc]
  refine ⟨zc,g,(eval c).trans (inv_mul_cancel₀ ne),fun b hb nz => ?_⟩
  have nz' : value W w b ≠ 0 := fun z => nz ((eval b).trans (by rw [z,mul_zero]))
  unfold W w at nz'
  rw [block_value] at nz'
  split at nz'
  next eq => exact off b eq hb nz'
  exact (nz' rfl).elim

end Erdos917.TraceFit.Cube
