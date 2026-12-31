import Erdos917.RegionFraction
import Erdos917.ProfileMargin79

/-!
# A fixed margin below 79 percent for each internal degree margin
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}
  {F : V → V → V → Fin 5} {R : V → V → Prop} {n e μ : ℕ}
  {a δ η ζ : ℝ}

/-- Every positive degree margin gives a uniform positive saving.
There is no assumption on the coloring of S. -/
theorem strict_79 (hp : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V], N ≤ Fintype.card V →
      ∀ (G : SimpleGraph V), EdgeCritical G 5 →
      ∀ μ : ℕ, (μ:ℝ) ≤ γ*Fintype.card V → MatchingBound G μ →
      ∀ S : Finset V, HighInside G S η →
        (S.card:ℝ) < (79/100 - saving (η/2)/20)*Fintype.card V := by
  have a := half_pos hp
  have eps := saving_pos a
  obtain ⟨α,ap,N,h⟩ := trim_critical hp (div_pos eps (by norm_num : (0:ℝ) < 20))
  obtain ⟨β,bp,M,q⟩ := parameters (half_pos a)
  refine ⟨min α β,lt_min ap bp,max N M,?_⟩
  intro V _ n G crit μ small low S high
  obtain ⟨n1,n2⟩ := max_le_iff.mp n
  have nn := Nat.cast_nonneg (α := ℝ) (Fintype.card V)
  obtain ⟨W,_,room,col,hi⟩ :=
    h n1 G crit μ (small.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) nn)) low S high
  obtain ⟨g,k,δ,t⟩ := q (Fintype.card V) μ n2
    (small.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) nn))
  have le := tuned_gap t a crit low hi col
  linarith only [le,room]

end Erdos917.Region
