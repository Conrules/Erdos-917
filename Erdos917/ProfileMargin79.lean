import Erdos917.ProfileGap
import Erdos917.ProfileTripartite

/-!
# A uniform gap below 79 percent for three-colorable regions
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
  {ε : ℝ}

noncomputable def saving (η : ℝ) := min (1/10) (η^2/26843545600)

theorem saving_pos (h : 0 < η) : 0 < saving η := by unfold saving; positivity

theorem saving_le (η : ℝ) : saving η ≤ 1/10 := min_le_left _ _

theorem Tune.paid {a : ℝ} (t : Tune (η/2) n μ g k δ)
    (ha : 0 ≤ a) (an : a ≤ n) (size : (n:ℝ) ≤ 4*a)
    (hη : 0 < η) (margin : η ≤ q) :
    charge a n g μ δ (↑(5*k+1 : ℕ)) + 2*saving η*a^2 ≤ a^2*q^2*(1/6710886400) := by
  have raw := t.budget ha an size (half_pos hη) (by linarith only [margin] : η/2 ≤ q/2)
  have e : saving η ≤ η^2/26843545600 := min_le_right _ _
  have l := mul_le_mul_of_nonneg_right e (sq_nonneg a)
  have r := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le margin 2) (sq_nonneg a)
  linarith only [raw,l,r,mul_nonneg (sq_nonneg a) (sq_nonneg q)]

theorem tuned_gap [Fintype V] (t : Tune (η/2) (Fintype.card V) μ g k δ)
    (hη : 0 < η) (crit : EdgeCritical G 5) (low : MatchingBound G μ)
    (h : HighInside G S η) (three : Three G S) :
    (S.card:ℝ) < (79/100 - saving η/10)*Fintype.card V := by
  obtain ⟨A,B,C,d⟩ := three.divide
  by_contra! bad
  have lower := mul_le_mul_of_nonneg_right (saving_le η)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
  have size : (Fintype.card V:ℝ) ≤ 4*A.card := by
    linarith only [bad,lower,d.largest.1,t.n1]
  have pos : 0 < (A.card:ℝ) := by linarith only [size,t.n1]
  have an : (A.card:ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ A
  have room : (↑(5*k+1 : ℕ):ℝ) < η*A.card := by
    linarith only [t.room pos size,mul_pos hη pos]
  obtain ⟨q,θ,margin,half,p⟩ := d.parts h pos hη room
  have fee := t.paid pos.le an size hη margin
  have few := matching_exceptions crit low t.pos t.lower t.first
  have ep := saving_pos hη
  have endgame := gap_internal crit p half low t.g1 ep.le (saving_le η) le_rfl few fee
  have total : (A.card:ℝ)+B.card+C.card = S.card := by exact_mod_cast d.total
  have whole : (A.card:ℝ)+B.card+C.card+(univ \ S).card = Fintype.card V := by
    exact_mod_cast d.partition
  linarith only [total,whole,bad,endgame,mul_le_mul_of_nonneg_left size ep.le,mul_pos ep pos]

end Erdos917.Profile
