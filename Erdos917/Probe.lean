import Erdos917.Flow
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Recovery in a product of kernels

Suppose a matrix satisfies a family of linear conditions on each
row and another on each column. If its entries on a set of pairs
determine the matrix, then the number of pairs is at least the
product of the two nullities. We choose coordinates on one kernel.
-/

namespace Erdos917
open Finset Module
open scoped Classical

variable {X Y I J K : Type*} [Fintype X] [Fintype Y]

noncomputable def probeMap (P : I → Set X) (r : I → X → ℚ) : (X → ℚ) →ₗ[ℚ] (I → ℚ) where
  toFun v i := ∑ x ∈ univ.filter (· ∈ P i), r i x * v x
  map_add' _ _ := by ext; simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' a v := by
    funext i
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

noncomputable abbrev probeKer (P : I → Set X) (r : I → X → ℚ) := LinearMap.ker (probeMap P r)

theorem probeKer.sum {P : I → Set X} {r : I → X → ℚ} (v : probeKer P r) (i : I) :
    ∑ x ∈ univ.filter (· ∈ P i), r i x * v.val x = 0 :=
  congrFun (LinearMap.mem_ker.mp v.property) i

theorem probeKer.lower [Fintype I] (P : I → Set X) (r : I → X → ℚ) :
    Fintype.card X - Fintype.card I ≤ finrank ℚ (probeKer P r) := by
  have h := (probeMap P r).finrank_range_add_finrank_ker
  have b := (probeMap P r).range.finrank_le
  rw [finrank_pi] at b h
  unfold probeKer
  omega

variable {P : I → Set X} {Q : J → Set Y} {H : X → Y → Prop}
    {r : I → X → ℚ} {s : J → Y → ℚ}

/-- Encode the coordinates by evaluating only on missing pairs. -/
private noncomputable def encodeMissing (H : X → Y → Prop) (P : I → Set X) (r : I → X → ℚ)
    (e : (K → ℚ) ≃ₗ[ℚ] probeKer Q s) :
    (K → probeKer P r) →ₗ[ℚ] ({z : X × Y // ¬H z.1 z.2} → ℚ) where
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

private theorem encode_injective (det : ∀ w : X → Y → ℚ,
      (∀ u j, ∑ v ∈ univ.filter (· ∈ Q j), s j v * w u v = 0) →
      (∀ i v, ∑ u ∈ univ.filter (· ∈ P i), r i u * w u v = 0) →
      (∀ u v, ¬H u v → w u v = 0) → ∀ u v, w u v = 0)
    (e : (K → ℚ) ≃ₗ[ℚ] probeKer Q s) :
    Function.Injective (encodeMissing H P r e) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc
  let v (x : X) (i : K) := (c i).val x
  let w (x : X) := e (v x)
  have off (x : X) (y : Y) (no : ¬H x y) : (w x).val y = 0 :=
    congrFun hc ⟨(x,y),no⟩
  have col (i : I) (y : Y) : ∑ x ∈ univ.filter (· ∈ P i), r i x * (w x).val y = 0 := by
    have hv : ∑ x ∈ univ.filter (· ∈ P i), r i x • v x = 0 := by
      funext k
      simp only [sum_apply,Pi.smul_apply,smul_eq_mul]
      exact probeKer.sum (c k) i
    have hw : ∑ x ∈ univ.filter (· ∈ P i), r i x • w x = 0 := by
      unfold w
      simp_rw [← map_smul]
      rw [← map_sum,hv,map_zero]
    have u := congrFun (congrArg Subtype.val hw) y
    simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower,sum_apply,Pi.smul_apply,
      smul_eq_mul,ZeroMemClass.coe_zero,Pi.zero_apply] using u
  have all (x : X) : w x = 0 := by
    apply Subtype.ext
    funext y
    exact det (fun u => (w u).val) (fun u j => probeKer.sum (w u) j) col off x y
  funext k
  apply Subtype.ext
  funext x
  have van : v x = 0 := e.injective ((all x).trans (map_zero e).symm)
  exact congrFun van k

theorem probe_product (det : ∀ w : X → Y → ℚ,
      (∀ u j, ∑ v ∈ univ.filter (· ∈ Q j), s j v * w u v = 0) →
      (∀ i v, ∑ u ∈ univ.filter (· ∈ P i), r i u * w u v = 0) →
      (∀ u v, ¬H u v → w u v = 0) → ∀ u v, w u v = 0) :
    finrank ℚ (probeKer P r) * finrank ℚ (probeKer Q s) ≤ missing H := by
  let e := (finBasis ℚ (probeKer Q s)).equivFun.symm
  have bound := LinearMap.finrank_le_finrank_of_injective (encode_injective det e)
  rw [finrank_pi,finrank_pi_fintype,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    mul_comm] at bound
  exact bound

end Erdos917
