import Erdos917.TravelPath
import Erdos917.CubeBlocks

/-!
# Changing the Hamming blocks at every step
-/

namespace Erdos917.TraceFit.Travel
open Finset SimpleGraph
open scoped Classical

open Cube

variable {C I D : Type*} [Fintype C] [Fintype I] [Fintype D]
  {block : ℕ → C → I} {σ : ℕ → C → D → ℚ} {L t : ℕ}


def jump (block : ℕ → C → I) (σ : ℕ → C → D → ℚ) (L i : ℕ) (c b : C) : Prop :=
  block i c = block i b ∧ Cube.dist (fun j => -σ i c j) (σ i b) ≤ L

def Valid (block : ℕ → C → I) (σ : ℕ → C → D → ℚ) (t : ℕ) : Prop :=
  ∀ i < t, (∀ c, Signs (σ i c)) ∧
    ∀ c b, block i c = block i b → σ i c = σ i b → c = b

noncomputable def codes (block : ℕ → C → I) (σ : ℕ → C → D → ℚ) (t L : ℕ) :
    Fin t × I × ↥(tail D (band (Fintype.card D) L)) → C → ℚ :=
  fun r => blockRows _ (block r.1.val) (σ r.1.val) r.2

omit [Fintype C] in
theorem single (h : Valid block σ t) (hd : L < Fintype.card D) (i : ℕ) (hi : i < t) :
    Move (blockRows (band (Fintype.card D) L) (block i) (σ i)) (jump block σ L i) := by
  intro c
  let A := band (Fintype.card D) L
  have le : A.card ≤ L := band_size _ _
  obtain ⟨hs,uniq⟩ := h i hi
  obtain ⟨a,diag,supp⟩ := center_row (hs c) (le.trans_lt hd)
  let U := blockRows A (block i) (σ i)
  let w := fun r : I × ↥(tail D A) => if r.1 = block i c then a r.2.val else 0
  have ne : value U w c ≠ 0 := by
    unfold U w
    rwa [block_value,if_pos rfl]
  let g := fun r => (value U w c)⁻¹ * w r
  have eq (b) : value U g b = (value U w c)⁻¹ * value U w b := by
    simp only [g,value,mul_sum,mul_assoc]
  refine ⟨g,fun b bad => ?_⟩
  rw [eq]
  by_cases e : c = b
  · subst b
    exact (inv_mul_cancel₀ ne).trans (if_pos rfl).symm
  rw [if_neg e]
  suffices value U w b = 0 by rw [this,mul_zero]
  unfold U w
  rw [block_value]
  split
  next same =>
    by_contra nz
    rcases supp _ (hs b) nz with eqs|near
    · exact e (uniq c b same eqs)
    exact bad ⟨same,near.trans le⟩
  rfl

theorem travel (h : Valid block σ t) (hd : L < Fintype.card D) :
    Move (codes block σ t L) (fun c => Walk (jump block σ L) c t) := by
  apply compose
  intro i hi c
  obtain ⟨a,ha⟩ := single h hd i hi c
  let j : Fin t := ⟨i,hi⟩
  refine ⟨fun r => if r.1 = j then a r.2 else 0,fun b bad => ?_⟩
  rw [value,Fintype.sum_prod_type,sum_eq_single j]
  · simpa only [ite_true,codes,j,value] using ha b bad
  · intro k _ ne
    simp [ne]
  simp

end Erdos917.TraceFit.Travel
