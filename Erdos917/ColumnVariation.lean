import Erdos917.ColumnBudget
import Erdos917.VariationThreshold

/-!
# The two residual tests in the logarithmic selection estimate
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

open TraceFit Rooted Avoiding EdgeRows

variable {V : Type*} {G F : SimpleGraph V} {X Y : Finset V}
  {P Q : V → V → Prop} {b r m k t : ℕ} {x y p q : V}
  {U : Fin r → V × Fin b → ℚ}
  [Fintype V] {δ ε : ℝ}

open Crossing
open Draw

variable {L K : ℝ} {B : Finset V}

noncomputable def cells (G : SimpleGraph V) (X Y : Finset V)
    (P Q : V → V → Prop) (x : V) : Finset V :=
  if x ∈ X then Y.filter (Bare G X Y P Q x) else ∅

noncomputable def collisions (G : SimpleGraph V) (Y : Finset V) (Q : V → V → Prop) (x z : V) : Finset V :=
  if x = z then ∅ else Y.filter (Single G Y Q x z)

omit [Fintype V] in
theorem clash_limit (right : Residual G Y Q k) (x z : V) :
    ((collisions G Y Q x z).card:ℝ) ≤ k := by
  unfold collisions
  split
  · simp
  exact Nat.cast_le.mpr (single_le right x z)

omit [Fintype V] in
theorem cells_mem {x y : V} (h : y ∈ cells G X Y P Q x) :
    x ∈ X ∧ y ∈ Y ∧ Bare G X Y P Q x y := by
  unfold cells at h
  split at h
  · exact ⟨by assumption,mem_filter.mp h⟩
  simp at h

theorem residual_length (G : SimpleGraph V) (X Y : Finset V) (P Q : V → V → Prop) :
    length (cells G X Y P Q) = Avoiding.count X Y (Bare G X Y P Q) := by
  unfold length Avoiding.count
  simp_rw [sum_boole]
  have eq : ∀ x, ((cells G X Y P Q x).card:ℝ) =
      if x ∈ X then ((Y.filter (Bare G X Y P Q x)).card:ℝ) else 0 := by
    intro x
    by_cases h : x ∈ X <;> simp [cells,h]
  simp_rw [eq]
  rw [← sum_filter]
  simp

theorem private_samples {I : Type*} [Fintype I] (left : Residual G X P m) (Y : Finset V) (i₀ : I) :
    Capacity (cells G X Y P Q) (collisions G Y Q) I m := by
  intro f b
  let N := cells G X Y P Q
  let A := tests N (collisions G Y Q) f
  let T := chosen (core N f) A b
  have valid (x : V) (hx : x ∈ T) (i : I) :
      x ∈ X ∧ f i ∈ Y ∧ Bare G X Y P Q x (f i) := by
    obtain ⟨mem,_⟩ := mem_filter.mp hx
    exact cells_mem ((mem_filter.mp mem).2 i)
  apply Nat.cast_le.mpr
  refine left T (fun x hx => (valid x hx i₀).1) ?_
  intro x hx
  obtain ⟨_,_,i,none⟩ := mem_filter.mp hx
  obtain ⟨_,_,p,off,q,away,cert⟩ := valid x hx i
  refine ⟨p,off,cert.1.2.1.symm,?_⟩
  intro z hz zp
  obtain ⟨sub,keep,_⟩ := mem_filter.mp hz
  obtain ⟨mem,y,_,_,_,_,h⟩ := valid z hz i
  rcases exposed away cert mem h.1.2.2.2.2 zp with eq|only
  · exact eq.symm
  by_contra ne
  have c : f i ∈ collisions G Y Q x z := by
    rw [collisions,if_neg (Ne.symm ne)]
    exact mem_filter.mpr ⟨y,only⟩
  have u := none z (mem_filter.mpr ⟨sub,c⟩)
  simp [keep] at u

omit [Fintype V] in
theorem swap_collision (G : SimpleGraph V) (Y : Finset V) (Q : V → V → Prop)
    (x z : V) : collisions G Y Q x z = collisions G Y Q z x := by
  by_cases eq : x = z
  · rw [eq]
  rw [collisions,collisions,if_neg eq,if_neg (Ne.symm eq)]
  ext y
  simp only [mem_filter]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨a,b,c,q,out,d,e⟩
    exact ⟨a,c,b,q,out,d,fun w hw zw xw => e w hw xw zw⟩
  · rintro ⟨a,b,c,q,out,d,e⟩
    exact ⟨a,c,b,q,out,d,fun w hw xw zw => e w hw zw xw⟩

theorem variation_bound (a : Residual G X P m) (b : Residual G Y Q r)
    (hL : 1 ≤ L) (n : 0 < Fintype.card V) (width : (r:ℝ) ≤ K)
    (pass : Variation.Pass (Fintype.card V) L m K) :
    L*Avoiding.count X Y (Bare G X Y P Q) < 2*(Fintype.card V:ℝ)^2 := by
  rw [← residual_length]
  refine Variation.obstruction hL pass.one (Nat.cast_nonneg _) n pass.scale
    (swap_collision G Y Q) (fun x => by simp [collisions])
    (fun x z => (clash_limit b x z).trans width) ?_ pass.log
  exact fun t ht => private_samples a Y (⟨0,by omega⟩ : Fin t)

end Erdos917.ColumnElim
