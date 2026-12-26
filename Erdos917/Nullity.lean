import Erdos917.Flow
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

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

variable {X Y I J K : Type*} [Fintype X] [Fintype Y]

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

/-- Encode the coordinates by evaluating only on missing pairs. -/
private noncomputable def encodeMissing (H : X → Y → Prop) (P : I → Set X)
    (e : (K → ℚ) ≃ₗ[ℚ] nullRows Q) :
    (K → nullRows P) →ₗ[ℚ] ({z : X × Y // ¬H z.1 z.2} → ℚ) where
  toFun c z := (e (fun i => (c i).val z.val.1)).val z.val.2
  map_add' c d := by
    funext z
    change (e ((fun i => (c i).val z.val.1) + (fun i => (d i).val z.val.1))).val z.val.2 = _
    rw [map_add]
    rfl
  map_smul' r c := by
    funext z
    change (e (r • (fun i => (c i).val z.val.1))).val z.val.2 = _
    rw [map_smul]
    rfl

private theorem encode_injective (cert : ∀ x y, H x y → Certified H P Q x y)
    (e : (K → ℚ) ≃ₗ[ℚ] nullRows Q) :
    Function.Injective (encodeMissing H P e) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc
  let v (x : X) (i : K) := (c i).val x
  let w (x : X) := e (v x)
  have off (x : X) (y : Y) (no : ¬H x y) : (w x).val y = 0 :=
    congrFun hc ⟨(x,y),no⟩
  have col (i : I) (y : Y) : ∑ x ∈ univ.filter (· ∈ P i), (w x).val y = 0 := by
    have hv : ∑ x ∈ univ.filter (· ∈ P i), v x = 0 := by
      funext k
      rw [sum_apply]
      exact nullRows.sum (c k) i
    have hw : ∑ x ∈ univ.filter (· ∈ P i), w x = 0 := by
      unfold w
      rw [← map_sum,hv,map_zero]
    rw [← sum_apply,← Submodule.coe_sum,hw]
    rfl
  have all (x : X) : w x = 0 := by
    apply Subtype.ext
    funext y
    by_cases h : H x y
    · obtain ⟨i,j,br⟩ := cert x y h
      exact br.zero_flow (fun u => (w u).val) (fun u => nullRows.sum (w u) j) (col i) off
    · exact off x y h
  funext k
  apply Subtype.ext
  funext x
  have van : v x = 0 := e.injective ((all x).trans (map_zero e).symm)
  exact congrFun van k

theorem nullity_product (cert : ∀ x y, H x y → Certified H P Q x y) :
    finrank ℚ (nullRows P) * finrank ℚ (nullRows Q) ≤ missing H := by
  let e := (finBasis ℚ (nullRows Q)).equivFun.symm
  have bound := LinearMap.finrank_le_finrank_of_injective (encode_injective cert e)
  rw [finrank_pi,finrank_pi_fintype,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    mul_comm] at bound
  exact bound

/-- A bound using only the numbers of witnesses, with truncated subtraction. -/
theorem witness_product [Fintype I] [Fintype J]
    (cert : ∀ x y, H x y → Certified H P Q x y) :
    (Fintype.card X - Fintype.card I) * (Fintype.card Y - Fintype.card J) ≤ missing H :=
  (Nat.mul_le_mul (nullRows.lower P) (nullRows.lower Q)).trans (nullity_product cert)

end Erdos917
