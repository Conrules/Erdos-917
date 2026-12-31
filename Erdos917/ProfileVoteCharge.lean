import Erdos917.ProfileVoteBound
import Erdos917.ProfileVoteRows

/-!
# A lower bound on the total request after the frequency cutoff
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

/-- The correction in the request includes the rounding allowance for
principal colors and the number of reversals in this deletion. -/
noncomputable def targetRequest (G : SimpleGraph V) (F : V → V → V → Fin 5)
    (D U K : Finset V) (ν r : ℕ) (e : V × V) :=
  request G (D \ K) ν (r+(reversedSet G F (U \ K) e).card) e.1

theorem request_point (G : SimpleGraph V) (F : V → V → V → Fin 5)
    (D U K : Finset V) (ν r : ℕ) (e : V × V) :
    (ν:ℝ)-r ≤ (targetRequest G F D U K ν r e:ℝ) +
      ((D \ K).card-(hits G (D \ K) e.1).card:ℝ) +
      (reversedSet G F (U \ K) e).card := by
  let n := (reversedSet G F (U \ K) e).card
  unfold targetRequest request
  rw [near_hits]
  have a : (hits G (D \ K) e.1).card ≤ (D \ K).card := card_le_card hits_sub
  have j : ν + (hits G (D \ K) e.1).card ≤
      ν - ((D \ K).card+(r+n)-(hits G (D \ K) e.1).card) + (D \ K).card+r+n := by
    omega
  have b := Nat.cast_le (α := ℝ) |>.mpr j
  simp only [Nat.cast_add,n] at b
  linarith only [b]

theorem Ballots.total_request (b : Ballots G A W R r F T ω δ)
    (cut : FrequencyCut U K (frequency G F T ω) l) (D : Finset V) (ν : ℕ) :
    ((ν:ℝ)-r)*(∑ e ∈ T, ω e) ≤
      (∑ e ∈ T, (targetRequest G F D U K ν r e:ℝ)*ω e) +
        vacancies G A (D \ K) + ((U.card:ℝ)+l+1)^2/4 := by
  have h := sum_le_sum (s := T) (fun e em =>
    mul_le_mul_of_nonneg_right (request_point G F D U K ν r e) (b.pos e em))
  simp only [add_mul,sum_add_distrib] at h
  rw [Finset.mul_sum]
  exact h.trans (add_le_add (add_le_add le_rfl (b.row_cost (D \ K)))
    (by rw [le_div_iff₀ (by norm_num),mul_comm]; exact cut.weighted))

theorem Ballots.mark (ballots : Ballots G A W R r F T ω δ)
    (e : Anchors G A X Y r) (p : Parts G A B C O q β r) (crit : EdgeCritical G 5)
    (sub : W ⊆ B) (wx : W ⊆ X) (wr : W ⊆ R) (cr : C ⊆ R)
    (bd : B ⊆ D) (cover : D ⊆ X ∪ U)
    (small : ∀ z ∈ W, (A.card:ℝ)-(hits G A z).card ≤ l)
    (cut : FrequencyCut U K (frequency G F T ω) (l+2*δ))
    {a : A} {b : W} (target : (a.val,b.val) ∈ T)
    (adj : G.Adj a.val b.val)
    (left : θ ≤ β) (right : θ ≤ 1-β) (vis : q*relative G A q b.val ≤ θ)
    (cap : (ν:ℝ) ≤ A.card*q+r)
    (high : 0 < targetRequest G F D U K ν r (a.val,b.val)) :
    Subrect G A (D \ K) A W O r (r+(reversedSet G F (U \ K) (a.val,b.val)).card) b a :=
  ballots.bridge e p crit sub wx wr cr bd cover small cut target adj left right vis
    (positive_room high cap)

end Erdos917.Profile
