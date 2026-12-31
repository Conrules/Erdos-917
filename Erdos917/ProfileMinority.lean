import Erdos917.ProfileProbe

/-!
# A majority color and two bounds on the opposite color classes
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

theorem minority_mass {u v b c : ℝ}
    (u0 : 0 ≤ u) (v0 : 0 ≤ v) (order : 2*u ≤ b)
    (t0 : 0 ≤ t) (bt : g ≤ b) (ct : t ≤ c) (few : 2*M < g*t)
    (cost : (b-u)*v+u*(c-v) ≤ M) :
    2*v < c ∧ v*g ≤ M ∧ u*t ≤ M := by
  have ne : 2*v < c := by
    by_contra! no
    linarith only [mul_nonneg (sub_nonneg.mpr order) (sub_nonneg.mpr no),
      mul_le_mul_of_nonneg_right bt t0,
      mul_le_mul_of_nonneg_left ct (show 0 ≤ b by linarith only [u0,order]),cost,few]
  refine ⟨ne,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left bt v0,mul_nonneg u0 (sub_nonneg.mpr ne.le),cost]
  · linarith only [mul_le_mul_of_nonneg_left ct u0,mul_nonneg v0 (sub_nonneg.mpr order),cost]

/-- Each color class is taken on the whole part, even at points
outside the neighborhood of the deleted edge. -/
noncomputable def group (B : Finset V) (f : V → Fin 5) (i : Fin 5) :=
  B.filter fun u => f u = i

theorem group_sub : group B f i ⊆ B := filter_subset _ _

theorem group_eq : v ∈ group B f i ↔ v ∈ B ∧ f v = i := mem_filter

theorem shade_group (B : Finset V) (f : V → Fin 5) (i : Fin 5) :
    (shade B f i).card = (group B f i).card := by
  apply card_bij (fun u _ => u.val)
  · exact fun v h => group_eq.mpr ⟨v.property,shade_iff.mp h⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro v h
    obtain ⟨vb,eq⟩ := group_eq.mp h
    exact ⟨⟨v,vb⟩,shade_iff.mpr eq,rfl⟩

theorem Parts.group_total (s : Parts G A B C O q θ r) (ax : x ∈ A)
    (pair : Tints G x f r {i,j}) :
    (A.card:ℝ)*(1-θ) < ((group B f i).card:ℝ)+(group B f j).card := by
  have a := pair.shade_sum B
  rw [shade_group,shade_group,near_hits] at a
  linarith only [s.side,s.deg_A ax,a]

theorem Parts.minority (s : Parts G A B C O q θ r) (ax : x ∈ A)
    (pair : Tints G x f r {i,j})
    (few : 2*vacancies G B C < (A.card*(1-θ))*(A.card*θ))
    (order : (group B f j).card ≤ (group B f i).card)
    (cost : (group B f i).card*((group C f i).card:ℝ) +
      (group B f j).card*((group C f j).card:ℝ) ≤ vacancies G B C) :
    (group C f i).card*(A.card*(1-θ)) ≤ vacancies G B C ∧
      (group B f j).card*(A.card*θ) ≤ vacancies G B C := by
  have e : ((group B f j).card:ℝ) ≤ (group B f i).card := Nat.cast_le.mpr order
  have left := s.group_total ax pair
  have right := s.flip.group_total ax pair
  exact (minority_mass (Nat.cast_nonneg (group B f j).card)
    (Nat.cast_nonneg (group C f i).card) (by linarith only [e] :
      2*((group B f j).card:ℝ) ≤ (group B f i).card+((group B f j).card:ℝ))
    (mul_nonneg s.pos.le (s.q0.le.trans s.le)) left.le
    (by linarith only [right] : A.card*θ ≤ (group C f i).card+((group C f j).card:ℝ))
    few (by linarith only [cost])).2

end Erdos917.Profile
