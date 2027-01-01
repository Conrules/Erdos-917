import Erdos917.ProfileClippedPlan

/-!
# The largest clipped column controls the weighted sum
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

theorem clip_total
    (s : Parts G A B C O q θ r)
    (sub : T ⊆ A ×ˢ W) (pos : ∀ w ∈ W, 0 ≤ ϕ w) (unit : (∑ w ∈ W, ϕ w) ≤ 1)
    (cap : ∀ e ∈ T, ω e ≤ ϕ e.2)
    (best : ∀ y ∈ W, clipSum G A B U R Z q y ≤ clipSum G A B U R Z q w) :
    (∑ e ∈ T, clipped G A B U R Z q e*ω e) ≤ clipSum G A B U R Z q w := by
  have non (e : V × V) (m : e ∈ A ×ˢ W) : 0 ≤ clipped G A B U R Z q e :=
    s.clipped_nonneg (mem_product.mp m).1 e.2
  have raw : (∑ e ∈ T, clipped G A B U R Z q e*ω e) ≤
      ∑ e ∈ A ×ˢ W, clipped G A B U R Z q e*ϕ e.2 := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun e em _ =>
      mul_nonneg (non e em) (pos _ (mem_product.mp em).2)))
    exact sum_le_sum (fun e em => mul_le_mul_of_nonneg_left (cap e em) (non e (sub em)))
  rw [sum_product,sum_comm] at raw
  have scale : clipSum G A B U R Z q w*(∑ y ∈ W, ϕ y) ≤ clipSum G A B U R Z q w :=
    mul_le_of_le_one_right (s.clipSum_nonneg w) unit
  rw [Finset.mul_sum] at scale
  refine raw.trans ((sum_le_sum ?_).trans scale)
  intro y ym
  simp only [←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (best y ym) (pos _ ym)

/-- One column suffices for the weighted bound. The choice depends
only on the contact plan, core and set of columns. -/
theorem Ballots.clipped_total (b : Ballots G A W R r F T ω δ)
    (s : Parts G A B C O q θ r) (e : Anchors G A X Y r) (sub : W ⊆ X) (wr : W ⊆ R)
    (adj : ∀ a ∈ T, G.Adj a.1 a.2)
    (pos : ∀ w ∈ W, 0 ≤ ϕ w) (unit : (∑ w ∈ W, ϕ w) ≤ 1)
    (cap : ∀ a ∈ T, ω a ≤ ϕ a.2) (hp : 0 < η) (dd : 0 ≤ δ)
    (le : (ν:ℝ) ≤ A.card*q)
    (best : ∀ y ∈ W, clipSum G A B U R Z q y ≤ clipSum G A B U R Z q w) :
    ((ν:ℝ)-r)*(∑ a ∈ T, ω a) ≤
      (∑ a ∈ T, (planRequest G F A B U R Z ν r a:ℝ)*ω a) +
        vacancies G A B + U.card*(A.card*η+2*δ/η) + clipSum G A B U R Z q w := by
  have h := sum_le_sum (s := T) (fun a am =>
    mul_le_mul_of_nonneg_right (clipped_point G F A B U R Z ν r a le) (b.pos a am))
  simp only [add_mul,sum_add_distrib] at h
  rw [Finset.mul_sum]
  exact h.trans (add_le_add (add_le_add (add_le_add le_rfl (b.row_cost B))
    (b.plan_reversals e sub wr adj pos unit cap hp dd U Z)) (clip_total s b.rectangle pos unit cap best))

end Erdos917.Profile
