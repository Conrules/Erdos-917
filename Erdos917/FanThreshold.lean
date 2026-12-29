import Erdos917.FanValues

/-!
# A lower bound on missing degrees for an edge of small total cost
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y : V}
    {A B C D Q P W R I J : Finset V} {i j k : ℕ} {Z H T L M s t α β r w d u : ℝ}

variable {K : Finset V}

theorem FanTariff.bound (p : FanTariff G F b D K α d r s)
    (tr : AnchorTriple F a b c) (crit : EdgeCritical G 5) (scr : Screened G F)
    (miss : ∀ z ∈ B, z ≠ b ∧ ¬F.Adj b z) (data : ShoreData G F b B j i k)
    (ac : cost F 4 a+cost F 4 c ≤ T)
    (one : cost F 4 a ≤ L) (two : cost F 4 c ≤ L)
    (rate : 1 ≤ r*(2*(Fintype.card V+2)-2*L-cost F 4 b-α-d))
    (left : 4 ≤ r*(1.6*(Fintype.card V+2)-T-cost F 4 b-α))
    (right : 4 ≤ s*(1.6*(Fintype.card V+2)-T-cost F 4 b-d))
    (amt : r*extraCost F (outNbr F b \ D) α+s*extraCost F D d+K.card ≤ H) :
    let z := (lackIn F B a:ℝ)+lackIn F B c
    (4*(Fintype.card V+2:ℝ)-4*cost F 4 b-3*T-H+2*z)*
      max 0 (2*(B.card:ℝ)-cost F 4 b-j-2*z) ≤ (holes F (outNbr F b) B:ℝ) := by
  intro z
  have rs := p.lower.trans p.rates
  refine le_trans ?_ (tr.fan_budget crit scr miss data
    (fun x hx => (p.basic hx).1) (fun x hx y hy xy h => ?_) (fun x hx => ?_)
    (p.mass.le.trans amt))
  · exact mul_le_mul_of_nonneg_right (by linarith only [ac]) (le_max_left _ _)
  · rcases h with ⟨ax,ay⟩|⟨cx,cy⟩
    · exact p.marked crit scr tr.ab.symm ax ay hx hy xy
        (rate.trans (mul_le_mul_of_nonneg_left (by linarith only [one]) p.lower))
    exact p.marked crit scr tr.bc cx cy hx hy xy
      (rate.trans (mul_le_mul_of_nonneg_left (by linarith only [two]) p.lower))
  exact p.four crit scr tr hx
    (left.trans (mul_le_mul_of_nonneg_left (by linarith only [ac]) p.lower))
    (right.trans (mul_le_mul_of_nonneg_left (by linarith only [ac]) rs))

theorem FanTariff.threshold (p : FanTariff G F b D K α d r s)
    (tr : AnchorTriple F a b c) (crit : EdgeCritical G 5) (scr : Screened G F)
    (miss : ∀ z ∈ B, z ≠ b ∧ ¬F.Adj b z) (data : ShoreData G F b B j i k)
    (ma : α ≤ cost F 4 a) (mc : α ≤ cost F 4 c)
    (rate : 1 ≤ r*(2*(Fintype.card V+2)-2*(T-α)-cost F 4 b-α-d))
    (left : 4 ≤ r*(1.6*(Fintype.card V+2)-T-cost F 4 b-α))
    (right : 4 ≤ s*(1.6*(Fintype.card V+2)-T-cost F 4 b-d))
    (amt : r*extraCost F (outNbr F b \ D) α+s*extraCost F D d+K.card ≤ H)
    (basic : 0 ≤ L) (base : L ≤ 4*(Fintype.card V+2:ℝ)-4*cost F 4 b-3*T-H)
    (top : (holes F (outNbr F b) B:ℝ) ≤ M)
    (first : M < L*(2*(B.card:ℝ)-cost F 4 b-j))
    (last : M < (L+2*t)*(2*(B.card:ℝ)-cost F 4 b-j-2*t)) :
    T < cost F 4 a+cost F 4 c ∨ t < (lackIn F B a:ℝ)+lackIn F B c := by
  by_contra! fail
  have bill := p.bound tr crit scr miss data fail.1 (by linarith only [fail.1,mc])
    (by linarith only [fail.1,ma]) rate left right amt
  exact fan_excludes (by positivity) fail.2 base top basic first last bill

end Erdos917
