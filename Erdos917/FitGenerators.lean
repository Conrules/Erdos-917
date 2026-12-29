import Erdos917.BridgeCount

/-!
# A common system of linear generators for two families of bridge witnesses
-/

namespace Erdos917.TraceFit
open Finset SimpleGraph Submodule Module
open scoped Classical

private theorem dimension_bound {D T : Type*} [Fintype D] [Fintype T]
    [DecidableEq T] (b : D → T → ℚ)
    (h : ∀ e : T, (fun z : T => if z = e then (1 : ℚ) else 0) ∈
      span ℚ (Set.range b)) :
    Fintype.card T ≤ Fintype.card D := by
  let M := span ℚ (Set.range b)
  have top : M = ⊤ := by
    apply top_unique
    intro g _
    have eq : g = ∑ e : T, g e • (fun z : T => if z = e then (1 : ℚ) else 0) := by
      funext z
      simp [Finset.sum_apply, smul_eq_mul]
    rw [eq]
    exact M.sum_mem fun i _ => M.smul_mem _ (h i)
  have le : finrank ℚ M ≤ Fintype.card D := finrank_range_le_card b
  rw [top, finrank_top, finrank_pi] at le
  exact le

variable {X Y A B T : Type*} [Fintype A] [Fintype B]

/-- Linear evaluation on a family of row vectors. -/
noncomputable def value (U : A → X → ℚ) (c : A → ℚ) (x : X) : ℚ :=
  ∑ i, c i * U i x

/-- Row and column projections of a target set. They can include dummy copies. -/
def Separated (x : T → X) (y : T → Y) (U : A → X → ℚ) (W : B → Y → ℚ)
    (e : T) : Prop :=
  ∃ (a : A → ℚ) (b : B → ℚ) (L : X → Prop) (R : Y → Prop),
    value U a (x e) = 1 ∧ value W b (y e) = 1 ∧ L (x e) ∧ ¬ R (y e) ∧
    ∀ z : T, z ≠ e → value U a (x z) ≠ 0 → value W b (y z) ≠ 0 → (L (x z) ↔ R (y z))

variable [Fintype X] [Fintype Y] [Fintype T]

omit [Fintype Y] [Fintype T] in
private theorem generated {D : Type*} (g : D → T → ℚ)
    (x : T → X) (y : T → Y) (W : B → Y → ℚ)
    (incl : ∀ (u : X) (j : B), ∃ d, g d = fun z => if x z = u then W j (y z) else 0)
    (f : X → ℚ) (b : B → ℚ) :
    (fun z => f (x z) * value W b (y z)) ∈ span ℚ (Set.range g) := by
  let h (u : X) (j : B) (z : T) := if x z = u then W j (y z) else 0
  have eq : (fun z => f (x z) * value W b (y z)) =
      ∑ j, b j • (∑ u, f u • h u j) := by
    funext z
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul,h,mul_ite,mul_zero,
      value,Fintype.sum_ite_eq,Finset.mul_sum,mul_left_comm]
  rw [eq]
  apply sum_mem
  intro j _
  apply smul_mem
  apply sum_mem
  intro u _
  exact smul_mem _ _ (subset_span (incl u j))

/-- Each target produces a distinct unit vector in a common subspace. -/
theorem count (x : T → X) (y : T → Y) (U : A → X → ℚ) (W : B → Y → ℚ)
    (cert : ∀ e, Separated x y U W e) :
    Fintype.card T ≤ Fintype.card X * Fintype.card B + Fintype.card Y * Fintype.card A := by
  let g : X × B ⊕ Y × A → T → ℚ := Sum.elim
    (fun u z => if x z = u.1 then W u.2 (y z) else 0)
    (fun v z => if y z = v.1 then U v.2 (x z) else 0)
  suffices h : Fintype.card T ≤ Fintype.card (X × B ⊕ Y × A) by
    simpa only [Fintype.card_sum,Fintype.card_prod] using h
  apply dimension_bound g
  intro e
  obtain ⟨a,b,L,R,eu,ew,l,r,cut⟩ := cert e
  let f (u : X) := if L u then value U a u else 0
  let h (v : Y) := if R v then value W b v else 0
  have s := generated g x y W (fun u j => ⟨Sum.inl (u,j),rfl⟩) f b
  have t := generated g y x U (fun v i => ⟨Sum.inr (v,i),rfl⟩) h a
  have eq : (fun z => if z = e then (1 : ℚ) else 0) =
      (fun z => f (x z) * value W b (y z)) - (fun z => h (y z) * value U a (x z)) := by
    funext z
    by_cases he : z = e
    · subst z
      simp [f,h,eu,ew,l,r]
    rw [if_neg he,Pi.sub_apply]
    by_cases h₁ : value U a (x z) = 0
    · simp [f,h₁]
    by_cases h₂ : value W b (y z) = 0
    · simp [h,h₂]
    have link := cut z he h₁ h₂
    by_cases hl : L (x z)
    · simp [f,h,hl,link.mp hl,mul_comm]
    simp [f,h,hl,mt link.mpr hl]
  rw [eq]
  exact (span ℚ (Set.range g)).sub_mem s t

end Erdos917.TraceFit
