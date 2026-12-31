import Erdos917.ColumnPower

/-!
# After an arbitrary sublinear set of vertices or a fitted family of incidences
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

open Real Filter Avoiding Rooted TraceFit

variable {A : ∀ n : ℕ, SimpleGraph (Fin n)}
  {D : ∀ n : ℕ, Finset (Fin n)} {m t : ℕ → ℕ} {ε : ℝ}
open SimpleGraph

/-- A subgraph is used only to test private selections. The colorings
and all bridge certificates are in the original critical graph. -/
theorem reduced_subgraph {V : Type*} [Fintype V] {G H : SimpleGraph V}
    {X : Finset V} {P : V → V → Prop} {t m : ℕ}
    (crit : EdgeCritical G 5) (le : H ≤ G)
    (trim : Rooted.Trimmed univ X t) (fit : Fits G X P t)
    (cover : ∀ p x, x ∈ X → G.Adj x p → ¬ P p x → H.Adj x p)
    (matching : MatchingBound H m) : Reduced G univ t (30*m) := by
  have col : H.Colorable 6 := by
    obtain ⟨c⟩ := crit.colorable
    exact ⟨Coloring.mk c (fun e => c.valid (le e))⟩
  refine ⟨X,P,trim,fit,?_⟩
  intro S sub priv
  apply matching.privateBound col id id S
  intro x hx
  obtain ⟨p,no,xp,only⟩ := priv x hx
  exact ⟨p,cover p x (sub hx) xp no,fun z hz zp => only z hz (le zp)⟩

/-- The removed vertices serve as the only explicitly listed witnesses. -/
theorem reduced_deletion {V : Type*} [Fintype V] {G : SimpleGraph V}
    {B : Finset V} {m : ℕ} (crit : EdgeCritical G 5)
    (low : MatchingBound (without G B) m) : Reduced G univ B.card (30*m) := by
  let X := univ \ B
  refine ⟨X,fun p _ => p ∈ B,⟨subset_univ _,?_⟩,of_list B X G le_rfl,?_⟩
  · apply card_le_card
    intro z hz
    exact Classical.byContradiction fun h => (mem_sdiff.mp hz).2
      (mem_sdiff.mpr ⟨mem_univ _,h⟩)
  · exact of_matching crit low (fun _ hx => (mem_sdiff.mp hx).2)

theorem Fourth.times_thirty (h : Fourth m) : Fourth (fun n => 30*m n) := by
  intro η p
  filter_upwards [h (η/30^4) (by positivity)] with n e
  push_cast
  linarith only [e]

theorem fitted_subgraph {H : ∀ n : ℕ, SimpleGraph (Fin n)}
    (crit : ∀ᶠ n in atTop, EdgeCritical (A n) 5)
    (budget : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, (t n:ℝ) ≤ η*n)
    (sub : ∀ᶠ n in atTop, H n ≤ A n)
    (rep : ∀ᶠ n in atTop, ∃ X P, Rooted.Trimmed univ X (t n) ∧ Fits (A n) X P (t n) ∧
      ∀ p x, x ∈ X → (A n).Adj x p → ¬ P p x → (H n).Adj x p)
    (low : ∀ᶠ n in atTop, MatchingBound (H n) (m n))
    (small : Fourth m) (he : 0 < ε) :
    ∀ᶠ n in atTop, ((A n).edgeSet.ncard:ℝ) < (1/4+ε)*(n:ℝ)^2 := by
  refine fourth_limit crit budget small.times_thirty ?_ he
  filter_upwards [crit,sub,rep,low] with n c le h l
  obtain ⟨X,P,trim,fit,cover⟩ := h
  exact reduced_subgraph c le trim fit cover l

/-- Only the induced matching number after deletion enters the
fourth-power condition. The deleted set can grow faster than that number. -/
theorem after_deletion (crit : ∀ᶠ n in atTop, EdgeCritical (A n) 5)
    (few : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ((D n).card:ℝ) ≤ η*n)
    (low : ∀ᶠ n in atTop, MatchingBound (without (A n) (D n)) (m n))
    (small : Fourth m) (he : 0 < ε) :
    ∀ᶠ n in atTop, ((A n).edgeSet.ncard:ℝ) < (1/4+ε)*(n:ℝ)^2 := by
  refine fourth_limit (t := fun n => (D n).card) crit few small.times_thirty ?_ he
  filter_upwards [crit,low] with n c l
  exact reduced_deletion c l

end Erdos917.ColumnElim
