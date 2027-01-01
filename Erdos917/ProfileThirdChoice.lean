import Erdos917.ProfileDualPrice
import Erdos917.ProfileThirdSizes

/-!
# Simultaneous tests on a single pair of exceptional sets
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
  {j₀ : ℕ} {S₁ S₂ D₀ : Finset V} {w₀ : V}
  {i₀ h₀ : ℕ} {t₁ : ℝ}

theorem SpineTests.choose_third (s : SpineTests G A B C O R q β r d j₀ k h₀)
    (order : β ≤ 1-β) (ratio : 3*q ≤ β)
    (trace : 2*(r:ℝ) ≤ A.card*q) (margin : 4*r ≤ k) :
    ∃ P Q, CommonPair G B C (A.card*q) (A.card*q+r) (A.card*(1-β)) (A.card*β) P Q ∧
      Anchors G (recovered G A B C P Q q β r) B C r ∧
      SideTest G A B C O R P Q q β r d j₀ k h₀ ∧
      SideTest G A C B O R Q P q (1-β) r d j₀ k h₀ := by
  have rows : ∀ x ∈ A, A.card*(1+q)+2*r+(r:ℝ) ≤
      ((hits G B x).card:ℝ)+(hits G C x).card := by
    intro x xa
    have rw0 := s.strong.row_hits xa
    rw [parts_union s.strong, Nat.cast_add,Nat.cast_add] at rw0
    have d0 : 2*(r:ℝ) ≤ k := by exact_mod_cast (show 2*r ≤ k by omega)
    linarith only [rw0,d0]
  have window := s.probe.parts.window_third (by linarith only [order]) ratio
    (show 0 < (r:ℝ) by exact_mod_cast s.probe.pos) rows (by linarith only [s.small])
  obtain ⟨P,Q,pair,anch,back⟩ := s.probe.parts.joint_sets window
  have alt := s.probe.parts.both_sides window pair
  obtain ⟨one,two,side,other,sum,cap⟩ := third_sizes s.strong.pos s.strong.q0
    order ratio (pair.first.trans s.small) (pair.second.trans s.small)
  refine ⟨P,Q,pair,back,⟨s,alt,anch,pair.sparse,pair.outsideC,one,side,other,
    ratio.trans order,sum,cap,trace,margin⟩,s.swap,alt.swap,anch.swap,
    ⟨pair.sparse.right,pair.sparse.left,pair.sparse.toB,pair.sparse.toC⟩,pair.outsideB,
    ?_,?_,side,?_,?_,?_,trace,margin⟩
  · linarith only [two]
  · linarith only [other]
  · linarith only [ratio]
  · linarith only [cap]
  · linarith only [sum]

end Erdos917.Profile
