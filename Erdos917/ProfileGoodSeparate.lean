import Erdos917.ProfileGoodOverlap
import Erdos917.ProfileGoodAdjacent

/-!
# Close points with second-part contacts form an independent set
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
  {ρ : ℝ}

theorem Anchors.close_nonadjacent (e : Anchors G W B C r)
    (s : Probe G A B C O R q β r d) (sub : W ⊆ A)
    (pr : p ∈ R) (ur : u ∈ R)
    (ym : y ∈ hits G B p) (zm : z ∈ hits G B u)
    (close : (A.card:ℝ) ≤ ((hits G A p).card:ℝ)+ρ)
    (near : (A.card:ℝ) ≤ ((hits G A u).card:ℝ)+ρ)
    (ample : 2*A.card*β+2*ρ ≤ (W.card:ℝ)) : ¬G.Adj p u := by
  intro pu
  linarith only [e.neighbor_A s sub pr ur pu ym zm close,near,ample]

def CloseSet (G : SimpleGraph V) (A B R : Finset V) (ρ : ℝ) : Set V :=
  {p | p ∈ R ∧ (hits G B p).Nonempty ∧ (A.card:ℝ) ≤ ((hits G A p).card:ℝ)+ρ}

theorem Anchors.close_independent (e : Anchors G W B C r)
    (s : Probe G A B C O R q β r d) (sub : W ⊆ A)
    (ample : 2*A.card*β+2*ρ ≤ (W.card:ℝ)) :
    G.IsIndepSet (CloseSet G A B R ρ) := by
  intro p hp u hu _
  obtain ⟨pr,⟨y,ym⟩,cp⟩ := hp
  obtain ⟨ur,⟨z,zm⟩,cu⟩ := hu
  exact e.close_nonadjacent s sub pr ur ym zm cp cu ample

end Erdos917.Profile
