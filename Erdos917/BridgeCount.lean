import Erdos917.Bridge
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
# Counting bridges by missing pairs

One representative of each left and right witness set is fixed. For
targets avoiding their own representatives, the unit vectors lie in a
space with three families of explicit generators. Only missing pairs
are needed to index these families.
-/

namespace Erdos917
open Module Submodule

variable {X Y I J : Type*}

/-- Restrict a bipartite relation to two prescribed subsets. -/
def box (H : X → Y → Prop) (P : Set X) (Q : Set Y) (x : X) (y : Y) : Prop :=
  x ∈ P ∧ y ∈ Q ∧ H x y

/-- Number of missing cross pairs, counted with multiplicity if either
side is indexed by a non-injective map. -/
noncomputable def missing (H : X → Y → Prop) [Fintype X] [Fintype Y] : ℕ := by
  classical
  exact Fintype.card {z : X × Y // ¬ H z.1 z.2}

private theorem card_le_of_deltas {D T : Type*} [Fintype D] [Fintype T]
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

/-- Fixed-representative bound. No regularity or disjointness assumptions
on the families of witness sets are imposed. -/
theorem bridgeCount [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    (H : X → Y → Prop) (P : I → Set X) (Q : J → Set Y)
    (x₀ : I → X) (y₀ : J → Y)
    (hx₀ : ∀ i, x₀ i ∈ P i) (hy₀ : ∀ j, y₀ j ∈ Q j)
    (T : Finset (X × Y))
    (cert : ∀ e ∈ T, ∃ i j, x₀ i ≠ e.1 ∧ y₀ j ≠ e.2 ∧
      Bridge (box H (P i) (Q j)) e.1 e.2) :
    T.card ≤ missing (fun x j => H x (y₀ j)) +
      (missing (fun i y => H (x₀ i) y) + missing (fun i j => H (x₀ i) (y₀ j))) := by
  classical
  let DX := {z : X × J // ¬ H z.1 (y₀ z.2)}
  let DY := {z : I × Y // ¬ H (x₀ z.1) z.2}
  let DZ := {z : I × J // ¬ H (x₀ z.1) (y₀ z.2)}
  let U (x : X) (j : J) (e : T) : ℚ :=
    if e.val.1 = x then (if e.val.2 ∈ Q j then 1 else 0) else 0
  let V (i : I) (y : Y) (e : T) : ℚ :=
    if e.val.2 = y then (if e.val.1 ∈ P i then 1 else 0) else 0
  let W (i : I) (j : J) (e : T) : ℚ :=
    if e.val.1 ∈ P i ∧ e.val.2 ∈ Q j then 1 else 0
  let gen : DX ⊕ DY ⊕ DZ → T → ℚ := Sum.elim
    (fun z : DX => U z.val.1 z.val.2)
    (Sum.elim (fun z : DY => V z.val.1 z.val.2) (fun z : DZ => W z.val.1 z.val.2))
  suffices bound : Fintype.card T ≤ Fintype.card (DX ⊕ DY ⊕ DZ) by
    rw [Fintype.card_coe, Fintype.card_sum, Fintype.card_sum] at bound
    exact bound
  apply card_le_of_deltas gen
  let M := span ℚ (Set.range gen)
  intro e
  obtain ⟨i,j,hx,hy,⟨heP,heQ,_⟩,L,R,hL,hR,hcut⟩ := cert e.val e.property
  let f (u : X) : ℚ := if L u then 1 else 0
  let g (v : Y) : ℚ := if R v then 1 else 0
  have agree {u : X} {v : Y} (hu : u ∈ P i) (hv : v ∈ Q j)
      (huv : H u v) (hne : u ≠ e.val.1 ∨ v ≠ e.val.2) : f u = g v := by
    have eq := hcut (u := u) (v := v) ⟨hu,hv,huv⟩ hne
    simp only [f,g,eq]
  let A (x : X) := if x ∈ P i then f x - g (y₀ j) else 0
  let B (y : Y) := if y ∈ Q j then f (x₀ i) - g y else 0
  let C := g (y₀ j) - f (x₀ i)
  have left : ∑ x : X, A x • U x j ∈ M := by
    apply M.sum_mem
    intro x _
    by_cases h : H x (y₀ j)
    · have hz : A x = 0 := by
        by_cases hp : x ∈ P i
        · simp [A,hp,agree hp (hy₀ j) h (.inr hy)]
        · simp [A,hp]
      rw [hz,zero_smul]
      exact M.zero_mem
    · exact M.smul_mem _ (subset_span ⟨Sum.inl (⟨(x,j),h⟩ : DX), rfl⟩)
  have right : ∑ y : Y, B y • V i y ∈ M := by
    apply M.sum_mem
    intro y _
    by_cases h : H (x₀ i) y
    · have hz : B y = 0 := by
        by_cases hq : y ∈ Q j
        · simp [B,hq,agree (hx₀ i) hq h (.inl hx)]
        · simp [B,hq]
      rw [hz,zero_smul]
      exact M.zero_mem
    · exact M.smul_mem _ (subset_span ⟨Sum.inr (.inl (⟨(i,y),h⟩ : DY)), rfl⟩)
  have middle : C • W i j ∈ M := by
    by_cases h : H (x₀ i) (y₀ j)
    · have hz : C = 0 := sub_eq_zero.mpr (agree (hx₀ i) (hy₀ j) h (.inl hx)).symm
      rw [hz,zero_smul]
      exact M.zero_mem
    · exact M.smul_mem _ (subset_span ⟨Sum.inr (.inr (⟨(i,j),h⟩ : DZ)), rfl⟩)
  have eq : (fun z : T => if z = e then (1 : ℚ) else 0) =
      (∑ x : X, A x • U x j) + (∑ y : Y, B y • V i y) + C • W i j := by
    funext z
    have au : (∑ x : X, A x • U x j) z =
        A z.val.1 * (if z.val.2 ∈ Q j then 1 else 0) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, U, mul_ite, mul_zero,
        Fintype.sum_ite_eq]
    have bv : (∑ y : Y, B y • V i y) z =
        B z.val.2 * (if z.val.1 ∈ P i then 1 else 0) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, V, mul_ite, mul_zero,
        Fintype.sum_ite_eq]
    simp only [Pi.add_apply, au, bv, Pi.smul_apply, smul_eq_mul, W, A, B, C]
    by_cases he : z = e
    · subst z
      simp [heP, heQ, f, g, hL, hR]
    simp only [if_neg he]
    by_cases hu : z.val.1 ∈ P i
    · by_cases hv : z.val.2 ∈ Q j
      · obtain ⟨_,_,_,_,⟨_,_,hz⟩,_⟩ := cert z.val z.property
        have hne : z.val.1 ≠ e.val.1 ∨ z.val.2 ≠ e.val.2 := by
          by_contra! hh
          exact he (Subtype.ext (Prod.ext hh.1 hh.2))
        simp [hu, hv, agree hu hv hz hne]
      · simp [hv]
    · simp [hu]
  rw [eq]
  exact M.add_mem (M.add_mem left right) middle

end Erdos917
