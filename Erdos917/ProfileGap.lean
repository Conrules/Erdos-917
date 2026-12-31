import Erdos917.ProfileAllowance

/-!
# Two moment estimates with a strict improvement in the outside mass
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open ColumnElim

variable {X Y : Type*} [Fintype X] [Fintype Y]
  {a q β w α D t J ε : ℝ} {N : Y → Finset X}
  {u : Y → ℝ} {seen : Y → Prop}

variable {Z : Type*} [Fintype Z] {H : Y → Finset Z}
variable {θ : ℝ} {M : Z → Finset X} {K : Z → Finset Y}
  {v : Z → ℝ} {good : Z → Prop}

theorem gap_shores (ha : 0 < a) (hq : 0 < q) (band : q ≤ θ)
    (half : θ ≤ 1/2) (w0 : 0 ≤ w) (ep : 0 ≤ ε) (eh : ε ≤ 1/10)
    (s : Reserve N H a q θ w ε u (fun _ => True)) (t : Reserve M K a q (1-θ) w ε v good)
    (hidden : ∀ z, ¬good z → θ ≤ q*v z)
    (many : a^2*(1+q) ≤ (∑ y, ((N y).card:ℝ)) + ∑ z, ((M z).card:ℝ)) :
    100*(2+2*q) < 79*(2+2*q+(w-ε)) := by
  have qh := band.trans half
  have first := two_shores ha hq band half w0 s.toShore t.toShore hidden many
  have w1 : 0 ≤ w-ε := by linarith only [first,eh,hq]
  by_cases ww : w ≤ 1
  · have left := s.fit ep ha hq qh band (by linarith only [qh,half]) ww
    have right := t.fit ep ha hq qh (by linarith only [qh,half])
      (by linarith only [band]) ww
    apply size_79 hq band half w1 left right hidden
    apply le_of_mul_le_mul_left _ (mul_pos (pow_pos ha 2) hq)
    linarith only [many,s.total ha,t.total ha]
  · linarith only [ww,qh,eh]

open SimpleGraph ColumnElim

variable {V : Type*} {G : SimpleGraph V} {A B C O : Finset V} {x y : V}
  {f : V → Fin 5} {r μ g : ℕ}
  {seen large : B → Prop} {b : B} {a : A}
  {E : B → Prop} {R : Finset V} {M : B → Finset A}
  {F : B → A → V → Fin 5}
  {a₀ : ℝ}
  {P Q : Finset (Fin 5)} {k : ℕ} {i j d l : Fin 5}
  {S : Finset V} {η δ γ : ℝ} {n : ℕ}
  
theorem gap_internal [Fintype V] (crit : EdgeCritical G 5)
    (p : Parts G A B C O q θ r) (half : θ ≤ 1/2)
    (low : MatchingBound G μ) (hg : 1 ≤ g)
    (ep : 0 ≤ ε) (eh : ε ≤ 1/10)
    (bound : 5*k+1 ≤ r)
    (few : ((exceptions G G.Adj k).card:ℝ) ≤ δ*(Fintype.card V)^2)
    (test : charge A.card (Fintype.card V) g μ δ r + 2*ε*(A.card:ℝ)^2 ≤
      (A.card:ℝ)^2*q^2*(1/6710886400)) :
    100*((A.card:ℝ)+B.card+C.card) <
      79*((A.card:ℝ)+B.card+C.card+O.card-ε*A.card) := by
  let W := (O.card:ℝ)/A.card
  have hW : W*A.card = O.card := div_mul_cancel₀ _ p.pos.ne'
  have w0 : 0 ≤ W := div_nonneg (Nat.cast_nonneg _) p.pos.le
  have first := p.buy crit low hg hW.ge ep le_rfl
    (by linarith only [half]) (seen := fun _ => True)
    (fun b _ => p.all_first b) bound few test
  have second := p.flip.buy crit low hg hW.ge ep
    (by linarith only [half] : θ ≤ 1-θ) (by linarith)
    (seen := bright G A C q θ) (fun _ ok => ok) bound few test
  have ratio := gap_shores p.pos p.q0 p.le half w0 ep eh first second
    (fun _ h => (lt_of_not_ge h).le) p.many
  have clear := mul_lt_mul_of_pos_right ratio p.pos
  linarith only [clear,hW,p.side,p.other]

end Erdos917.Profile
