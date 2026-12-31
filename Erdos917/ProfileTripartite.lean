import Erdos917.ProfileSort
import Erdos917.ProfileNormalize
import Erdos917.ProfileAutomatic
import Erdos917.ProfileTune

/-!
# The 79 percent bound for every three-colorable induced subgraph above half minimum degree
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph ColumnElim

variable {V : Type*} {G : SimpleGraph V} {A B C O : Finset V} {x y : V}
  {f : V → Fin 5} {r μ g : ℕ}
  {seen large : B → Prop} {b : B} {a : A}
  {E : B → Prop} {R : Finset V} {M : B → Finset A}
  {F : B → A → V → Fin 5}
  {a₀ q θ β w : ℝ}
  {P Q : Finset (Fin 5)} {k : ℕ} {i j d l : Fin 5}
  {S : Finset V} {η δ γ : ℝ} {n : ℕ}

theorem Tune.budget {a : ℝ} (t : Tune η n μ g k δ)
    (ha : 0 ≤ a) (an : a ≤ n) (size : (n:ℝ) ≤ 4*a)
    (hη : 0 < η) (margin : η ≤ q) :
    charge a n g μ δ (↑(5*k+1 : ℕ)) ≤ a^2*q^2*(1/6710886400) := by
  push_cast
  exact charge_fit ha an size hη margin t.pos t.pay
    (charge_le ha t.n1 an t.pos t.enough t.small t.second t.upper)

theorem Tune.room {a : ℝ} (t : Tune η n μ g k δ)
    (ha : 0 < a) (size : (n:ℝ) ≤ 4*a) :
    (↑(5*k+1 : ℕ):ℝ) < η*a := by
  push_cast
  linarith only [t.upper,mul_le_mul_of_nonneg_left size t.pos.le,
    mul_le_mul_of_nonneg_right t.margin ha.le,mul_pos t.pos ha]

theorem tuned_79 [Fintype V] (t : Tune η (Fintype.card V) μ g k δ)
    (hη : 0 < η) (crit : EdgeCritical G 5) (low : MatchingBound G μ)
    (h : HighInside G S η) (three : Three G S) :
    100*S.card < 79*Fintype.card V := by
  obtain ⟨A,B,C,d⟩ := three.divide
  by_contra! bad
  have size : (Fintype.card V:ℝ) ≤ 4*A.card := by
    have miss : (79:ℝ)*Fintype.card V ≤ 100*S.card := by exact_mod_cast bad
    linarith only [miss,d.largest.1,t.n1]
  have pos : 0 < (A.card:ℝ) := by linarith only [size,t.n1]
  have an : (A.card:ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ A
  obtain ⟨q,θ,margin,half,p⟩ := d.parts h pos hη (t.room pos size)
  have fee := t.budget pos.le an size hη margin
  have endgame := numeric_79 crit p half d.partition low t.g1 t.pos t.lower le_rfl t.first fee
  rw [d.total] at endgame
  exact endgame.not_ge bad

/-- The constants are uniform in the subset and the host graph.
The subset only needs a three-coloring and an internal degree margin. -/
theorem tripartite_79 {η : ℝ} (hη : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V], N ≤ Fintype.card V →
      ∀ (G : SimpleGraph V), EdgeCritical G 5 →
      ∀ μ : ℕ, (μ:ℝ) ≤ γ*Fintype.card V → MatchingBound G μ →
      ∀ S : Finset V, HighInside G S η → Three G S →
        100*S.card < 79*Fintype.card V := by
  obtain ⟨γ,pos,N,params⟩ := parameters hη
  refine ⟨γ,pos,N,?_⟩
  intro V _ hn G crit μ small low S high three
  obtain ⟨g,k,δ,t⟩ := params (Fintype.card V) μ hn small
  exact tuned_79 t hη crit low high three

end Erdos917.Profile
