import Erdos917.Probe

/-!
# A rank product bound without a private-set hypothesis

Take vectors summing to zero on each witness set on a shore. The
product of the dimensions of the two spaces is at most the number
of missing pairs. Indeed a matrix in their tensor product is
determined by its entries on the missing pairs. We work directly
in coordinates, choosing a basis on just one shore.
-/

namespace Erdos917
open Finset Module
open scoped Classical

variable {X Y I J : Type*} [Fintype X] [Fintype Y]

/-- Sum a vector over each witness set. -/
noncomputable def witnessMap (P : I → Set X) : (X → ℚ) →ₗ[ℚ] (I → ℚ) where
  toFun v i := ∑ x ∈ univ.filter (· ∈ P i), v x
  map_add' _ _ := by ext; simp only [Pi.add_apply,sum_add_distrib]
  map_smul' _ _ := by ext; simp only [Pi.smul_apply, RingHom.id_apply,smul_sum]

/-- No independence of the witness rows is assumed. -/
noncomputable abbrev nullRows (P : I → Set X) := LinearMap.ker (witnessMap P)

theorem nullRows.sum {P : I → Set X} (v : nullRows P) (i : I) :
    ∑ x ∈ univ.filter (· ∈ P i), v.val x = 0 :=
  congrFun (LinearMap.mem_ker.mp v.property) i

theorem nullRows.lower [Fintype I] (P : I → Set X) :
    Fintype.card X - Fintype.card I ≤ finrank ℚ (nullRows P) := by
  have h := (witnessMap P).finrank_range_add_finrank_ker
  have r := (witnessMap P).range.finrank_le
  rw [finrank_pi] at r h
  unfold nullRows
  omega

variable {P : I → Set X} {Q : J → Set Y} {H : X → Y → Prop}

private theorem probe_one (P : I → Set X) :
    probeMap P (fun _ _ => 1) = witnessMap P := by
  ext
  simp [probeMap,witnessMap]

theorem nullity_product (cert : ∀ x y, H x y → Certified H P Q x y) :
    finrank ℚ (nullRows P) * finrank ℚ (nullRows Q) ≤ missing H := by
  unfold nullRows
  rw [← probe_one,← probe_one]
  apply probe_product (P := P) (Q := Q) (r := fun _ _ => 1) (s := fun _ _ => 1)
  intro w rows cols off x y
  by_cases h : H x y
  · obtain ⟨i,j,br⟩ := cert x y h
    simp only [one_mul] at rows cols
    exact br.zero_flow w (fun u => rows u j) (cols i) off
  · exact off x y h

/-- A bound using only the numbers of witnesses, with truncated subtraction. -/
theorem witness_product [Fintype I] [Fintype J]
    (cert : ∀ x y, H x y → Certified H P Q x y) :
    (Fintype.card X - Fintype.card I) * (Fintype.card Y - Fintype.card J) ≤ missing H :=
  (Nat.mul_le_mul (nullRows.lower P) (nullRows.lower Q)).trans (nullity_product cert)

end Erdos917
