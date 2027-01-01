import Erdos917.ProfileClipFilter

/-!
# Using the full request except on columns with many missing neighbors
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d α μ : ℕ} {q θ β δ E τ η : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}
  {Ω : ℝ} {κ ν : ℕ}
  {D H X₁ Y₁ : Finset V} {i j : Fin 5} {M m l t g : ℝ}
  {T : Finset (V × V)} {K : Finset V} {ω : V × V → ℝ} {ϕ : V → ℝ}
  {Z : V → Finset V} {L₀ : V → Prop}
  {J D₁ D₂ : Finset V} {d₀ : V → ℕ}
  {c₁ c₂ c₃ : V → V} {e : V × V} {ρ ξ ℓ γ : ℝ}

noncomputable def thinRequest (G : SimpleGraph V) (F : V → V → V → Fin 5)
    (A B U R D : Finset V) (Z : V → Finset V) (ν r : ℕ) (e : V × V) :=
  if e.2 ∈ D then planRequest G F A B U R Z ν r e else request G B ν r e.1

theorem thin_point (G : SimpleGraph V) (F : V → V → V → Fin 5)
    (A B U R D : Finset V) (Z : V → Finset V) (ν r : ℕ) (e : V × V)
    (le : (ν:ℝ) ≤ A.card*q) :
    (ν:ℝ)-r ≤ (thinRequest G F A B U R D Z ν r e:ℝ) +
      ((B.card:ℝ)-(hits G B e.1).card) +
      (reversedSet G F (U \ leaveOut G A U R Z e) e).card +
      (if e.2 ∈ D then clipped G A B U R Z q e else 0) := by
  by_cases c : e.2 ∈ D
  · rw [thinRequest,if_pos c,if_pos c]
    exact clipped_point G F A B U R Z ν r e le
  rw [thinRequest,if_neg c,if_neg c,add_zero]
  have h : ν + (hits G B e.1).card ≤ request G B ν r e.1 + B.card + r := by
    rw [request,near_hits]
    have m := card_le_card (show hits G B e.1 ⊆ B from hits_sub)
    omega
  have v := Nat.cast_le (α := ℝ) |>.mpr h
  simp only [Nat.cast_add] at v
  linarith only [v,Nat.cast_nonneg (α := ℝ)
    (reversedSet G F (U \ leaveOut G A U R Z e) e).card]

theorem Ballots.thin_total (b : Ballots G A W R r F T ω δ)
    (s : Parts G A B C O q θ r) (e : Anchors G A X Y r) (sub : W ⊆ X) (wr : W ⊆ R)
    (adj : ∀ a ∈ T, G.Adj a.1 a.2)
    (pos : ∀ w ∈ W, 0 ≤ ϕ w) (unit : (∑ w ∈ W, ϕ w) ≤ 1)
    (cap : ∀ a ∈ T, ω a ≤ ϕ a.2) (hp : 0 < η) (dd : 0 ≤ δ)
    (le : (ν:ℝ) ≤ A.card*q) (cols : D ⊆ W)
    (best : ∀ y ∈ W, clipSum G A B U R Z q y ≤ clipSum G A B U R Z q w) :
    ((ν:ℝ)-r)*(∑ a ∈ T, ω a) ≤
      (∑ a ∈ T, (thinRequest G F A B U R D Z ν r a:ℝ)*ω a) +
        vacancies G A B + U.card*(A.card*η+2*δ/η) +
        clipSum G A B U R Z q w*(∑ y ∈ D, ϕ y) := by
  have h := sum_le_sum (s := T) (fun a am =>
    mul_le_mul_of_nonneg_right (thin_point G F A B U R D Z ν r a le) (b.pos a am))
  simp only [add_mul,sum_add_distrib] at h
  rw [Finset.mul_sum]
  exact h.trans (add_le_add (add_le_add (add_le_add le_rfl (b.row_cost B))
    (b.plan_reversals e sub wr adj pos unit cap hp dd U Z)) (clip_filter s cols b.rectangle pos cap best))

end Erdos917.Profile
