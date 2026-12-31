import Erdos917.ProfileData
import Erdos917.ProfileDouble

/-!
# A finite size estimate under internal degree and deletion coloring hypotheses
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

/-- Conditional finite estimate for a six-critical graph. No
criticality of the subgraph on the three parts is required. -/
theorem critical_79 (crit : EdgeCritical G 5)
    (p : Parts G A B C O q θ r) (half : θ ≤ 1/2)
    (low : MatchingBound G μ) (hg : 1 ≤ g)
    (onB : Typical G A B C q r μ g (fun _ => True))
    (onC : Typical G A C B q r μ g (bright G A C q θ)) :
    100*(A.card+B.card+C.card) < 79*(A.card+B.card+C.card+O.card) := by
  let W := (O.card:ℝ)/A.card
  have hW : W*A.card = O.card := div_mul_cancel₀ _ p.pos.ne'
  have w0 : 0 ≤ W := div_nonneg (Nat.cast_nonneg _) p.pos.le
  have first := p.shore crit low hg hW.ge le_rfl
    (by linarith only [half]) (fun b _ => p.all_first b) onB
  have second := p.flip.shore crit low hg hW.ge
    (by linarith only [half] : θ ≤ 1-θ) (by linarith) (fun _ ok => ok) onC
  have ratio := two_shores p.pos p.q0 p.le half w0 first second
    (fun _ h => (lt_of_not_ge h).le) p.many
  have clear := mul_lt_mul_of_pos_right ratio p.pos
  have out : 100*((A.card:ℝ)+B.card+C.card) <
      79*((A.card:ℝ)+B.card+C.card+O.card) := by
    linarith only [clear,hW,p.side,p.other]
  exact_mod_cast out

theorem whole_79 [Fintype V] (crit : EdgeCritical G 5)
    (p : Parts G A B C O q θ r) (half : θ ≤ 1/2)
    (partition : A.card+B.card+C.card+O.card = Fintype.card V)
    (low : MatchingBound G μ) (hg : 1 ≤ g)
    (onB : Typical G A B C q r μ g (fun _ => True))
    (onC : Typical G A C B q r μ g (bright G A C q θ)) :
    100*(A.card+B.card+C.card) < 79*Fintype.card V := by
  rw [← partition]
  exact critical_79 crit p half low hg onB onC

end Erdos917.Profile
