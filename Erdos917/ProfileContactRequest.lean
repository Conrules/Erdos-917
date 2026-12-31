import Erdos917.ProfileContactMark
import Erdos917.ProfileContactCost
import Erdos917.ProfileContactTotal
import Erdos917.ProfileColumnTotal

/-!
# The total price requested after the exceptional row discount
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

theorem plan_point (G : SimpleGraph V) (F : V → V → V → Fin 5)
    (A D U R : Finset V) (Z : V → Finset V) (ν r : ℕ) (e : V × V) :
    (ν:ℝ)-r ≤ (planRequest G F A D U R Z ν r e:ℝ) +
      ((D.card:ℝ)-(hits G D e.1).card) +
      (reversedSet G F (U \ leaveOut G A U R Z e) e).card +
      min (ν:ℝ) (discount G A U R Z e:ℝ) := by
  let K := leaveOut G A U R Z e
  let u := discount G A U R Z e
  have base := request_point G F D U K (ν-u) r e
  have inc := missing_subset (L := D \ K) (D := D) G e.1 sdiff_subset
  have diff : (ν:ℝ) = ((ν-u:ℕ):ℝ)+min (ν:ℝ) (u:ℝ) := by
    exact_mod_cast (show ν = ν-u+min ν u by omega)
  unfold planRequest
  dsimp [K,u] at base inc diff
  linarith only [base,inc,diff]

theorem Ballots.plan_total (b : Ballots G A W R r F T ω δ)
    (e : Anchors G A X Y r) (sub : W ⊆ X) (wr : W ⊆ R)
    (adj : ∀ a ∈ T, G.Adj a.1 a.2)
    (pos : ∀ w ∈ W, 0 ≤ ϕ w) (unit : (∑ w ∈ W, ϕ w) ≤ 1)
    (cap : ∀ a ∈ T, ω a ≤ ϕ a.2) (hp : 0 < η) (dd : 0 ≤ δ)
    (c : ContactPlan G A U R Z) (D : Finset V) (ν : ℕ) :
    ((ν:ℝ)-r)*(∑ a ∈ T, ω a) ≤
      (∑ a ∈ T, (planRequest G F A D U R Z ν r a:ℝ)*ω a) +
        vacancies G A D + U.card*(A.card*η+2*δ/η) + planCost U.card ν := by
  have h := sum_le_sum (s := T) (fun a am =>
    mul_le_mul_of_nonneg_right (plan_point G F A D U R Z ν r a) (b.pos a am))
  simp only [add_mul,sum_add_distrib] at h
  rw [Finset.mul_sum]
  exact h.trans (add_le_add (add_le_add (add_le_add le_rfl (b.row_cost D))
    (b.plan_reversals e sub wr adj pos unit cap hp dd U Z)) (c.total b.rectangle pos unit cap ν))

end Erdos917.Profile
