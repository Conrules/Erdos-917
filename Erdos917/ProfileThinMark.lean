import Erdos917.ProfileThinCert
import Erdos917.ProfileColumnSubrect

/-!
# Certificates for all positive requests at the column cutoff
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

open ColumnElim

theorem Ballots.thin_mark (ballots : Ballots G A W R r F T ω δ)
    (e : Anchors G A X Y r) (p : Parts G A B C O q β r) (crit : EdgeCritical G 5)
    (sub : W ⊆ B) (wx : W ⊆ X) (cr : C ⊆ R)
    (cover : B ⊆ X ∪ U)
    (cut : ContactPlan G A U R Z)
    {a : A} {b : W} (target : (a.val,b.val) ∈ T)
    (adj : G.Adj a.val b.val)
    (left : θ ≤ β) (right : θ ≤ 1-β) (vis : q*relative G A q b.val ≤ θ)
    (cap : (ν:ℝ) ≤ A.card*q+r)
    (high : 0 < thinRequest G F A B U R (thinCols G W C (A.card*q)) Z ν r (a.val,b.val)) :
    ThinCert G A B U W R O (thinCols G W C (A.card*q)) r F Z b a := by
  unfold ThinCert
  split
  · rename_i thin
    simp only [thinRequest,if_pos thin] at high
    exact ballots.plan_mark e p crit sub wx cr (Subset.refl B) cover cut
      target adj left right vis cap high
  rename_i good
  apply ballots.column_subrect e p crit sub wx target adj left right vis
  exact le_of_not_gt fun h => good (mem_filter.mpr ⟨b.property,h⟩)

end Erdos917.Profile
