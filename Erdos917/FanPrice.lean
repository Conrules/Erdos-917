import Erdos917.FanThreshold
import Erdos917.WeightedDemand

/-!
# Increase an edge price by charging missing pairs on the other shore
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y : V}
    {A B C D Q P W R I J : Finset V} {i j k : ℕ} {Z H T L M s t α β r w d u : ℝ}

/-- An edge of small total cost misses many columns in B. -/
def FanStep (F : SimpleGraph V) (B W : Finset V) (T t : ℝ) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, F.Adj x y →
    T < cost F 4 x+cost F 4 y ∨ t < (lackIn F B x:ℝ)+lackIn F B y

noncomputable def fanExcess (F : SimpleGraph V) (B : Finset V) (α r : ℝ) (x : V) :=
  cost F 4 x-α+r*(lackIn F B x:ℝ)

variable {K : Finset V}

theorem FanTariff.step (p : FanTariff G F b D K α d r s)
    (crit : EdgeCritical G 5) (scr : Screened G F)
    (miss : ∀ z ∈ B, z ≠ b ∧ ¬F.Adj b z) (data : ShoreData G F b B j i k)
    (sub : W ⊆ outNbr F b) (baseW : ∀ x ∈ W, α ≤ cost F 4 x)
    (rate : 1 ≤ r*(2*(Fintype.card V+2)-2*(T-α)-cost F 4 b-α-d))
    (left : 4 ≤ r*(1.6*(Fintype.card V+2)-T-cost F 4 b-α))
    (right : 4 ≤ s*(1.6*(Fintype.card V+2)-T-cost F 4 b-d))
    (amt : r*extraCost F (outNbr F b \ D) α+s*extraCost F D d+K.card ≤ H)
    (basic : 0 ≤ L) (base : L ≤ 4*(Fintype.card V+2:ℝ)-4*cost F 4 b-3*T-H)
    (top : (holes F (outNbr F b) B:ℝ) ≤ M)
    (first : M < L*(2*(B.card:ℝ)-cost F 4 b-j))
    (last : M < (L+2*t)*(2*(B.card:ℝ)-cost F 4 b-j-2*t)) :
    FanStep F B W T t := by
  intro x hx y hy xy
  have tr : AnchorTriple F x b y :=
    ⟨((mem_outNbr F).mp (sub hx)).symm,xy,(mem_outNbr F).mp (sub hy)⟩
  exact p.threshold tr crit scr miss data (baseW _ hx) (baseW _ hy)
    rate left right amt basic base top first last

theorem fanExcess_sum (F : SimpleGraph V) (B W : Finset V) (α r : ℝ) :
    ∑ x ∈ W, fanExcess F B α r x = extraCost F W α+r*holes F W B := by
  unfold extraCost fanExcess holes
  rw [sum_add_distrib,← mul_sum,Nat.cast_sum]

theorem fanExcess_le (hr : 0 ≤ r) (F : SimpleGraph V) (B : Finset V) (α : ℝ) (x : V) :
    cost F 4 x-α ≤ fanExcess F B α r x :=
  le_add_of_nonneg_right (mul_nonneg hr (Nat.cast_nonneg _))

theorem FanStep.prices (step : FanStep F B W T t)
    (crit : EdgeCritical G 5) (scr : Screened G F)
    (tr : ∀ x ∈ W, F.Adj b x)
    (floor : ∀ x ∈ W, α ≤ cost F 4 x)
    (base : ∀ x ∈ W, ∀ y ∈ W, F.Adj x y → β ≤ cost F 4 x-α+(cost F 4 y-α))
    (hr : 0 ≤ r) (one : w ≤ T-2*α) (two : w ≤ β+r*t)
    (three : 2*w ≤ 1.6*(Fintype.card V+2)-cost F 4 b-3*α) :
    Concentration.Prices F (fanExcess F B α r) W w w := by
  have pay := fanExcess_le hr F B α
  refine ⟨fun x hx => le_trans (sub_nonneg.mpr (floor x hx)) (pay x),?_,?_,?_⟩
  · intro x hx y hy xy
    rcases step x hx y hy xy with l|h
    · linarith only [one,l,pay x,pay y]
    unfold fanExcess
    linarith only [two,base x hx y hy xy,mul_le_mul_of_nonneg_left h.le hr]
  · intro x hx y hy z hz xy xz yz
    have tri : AnchorTriple F b x y := ⟨tr x hx,tr y hy,xy⟩
    have low := tri.shifted_cost_16 crit scr.narrow scr.le (tr _ hz) xz yz
    linarith only [three,low,pay x,pay y,pay z]
  intro x hx y hy z hz v hv xy xz xv yz yv
  have tri : AnchorTriple F b x y := ⟨tr x hx,tr y hy,xy⟩
  exact tri.retained_independent crit scr.toCoupled scr.le (tr _ hz) xz yz (tr _ hv) xv yv

end Erdos917
