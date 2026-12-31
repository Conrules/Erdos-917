import Erdos917.RegionCritical
import Erdos917.ProfileTripartite

/-!
# A size bound with no coloring hypothesis on the chosen region
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}
  {F : V → V → V → Fin 5} {R : V → V → Prop} {n e μ : ℕ}
  {a δ η ζ : ℝ}

/-- The error is additive in the fraction of host vertices.
The induced subgraph on S need not have any specified coloring. -/
theorem region_79 (hp : 0 < η) (zp : 0 < ζ) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V], N ≤ Fintype.card V →
      ∀ (G : SimpleGraph V), EdgeCritical G 5 →
      ∀ μ : ℕ, (μ:ℝ) ≤ γ*Fintype.card V → MatchingBound G μ →
      ∀ S : Finset V, HighInside G S η →
        (S.card:ℝ) < (79/100+ζ)*Fintype.card V := by
  obtain ⟨α,ap,N,h⟩ := trim_critical hp zp
  obtain ⟨β,bp,M,q⟩ := tripartite_79 (half_pos hp)
  refine ⟨min α β,lt_min ap bp,max N M,?_⟩
  intro V _ n G crit μ small low S high
  obtain ⟨n1,n2⟩ := max_le_iff.mp n
  have nn := Nat.cast_nonneg (α := ℝ) (Fintype.card V)
  obtain ⟨W,_,room,col,hi⟩ :=
    h n1 G crit μ (small.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) nn)) low S high
  have le := q n2 G crit μ
    (small.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) nn)) low W hi col
  have bound : 100*(W.card:ℝ) < 79*Fintype.card V := by exact_mod_cast le
  linarith only [room,bound]

end Erdos917.Region
