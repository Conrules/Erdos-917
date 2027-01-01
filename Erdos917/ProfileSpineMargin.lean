import Erdos917.ProfileSpineBound
import Erdos917.ProfileSelectedFund

/-!
# Using the extra degree margin at the exact vacancy threshold
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L T : Finset V} {u v x y z p b : V}
  {r k d i j ℓ t h n : ℕ} {q β : ℝ} {w : ℕ → V} {f : V → Fin 5}
  {α κ ν : ℕ} {Ω : ℝ}

/-- The parameter used to select the last vertex also absorbs both
errors in the two three-edge path counts. -/
theorem SpineTests.margin_sq (s : SpineTests G A B C O R q β r d k t h) :
    2*r*((B.card:ℝ)+C.card) ≤ (t:ℝ)^2 := by
  let m : ℝ := (B ∪ C).card
  have eq : m = A.card*(1+2*q) := s.strong.total_T
  have aq := mul_pos s.strong.pos s.strong.q0
  have gap : A.card*q < m := by linarith only [eq,aq,s.strong.pos]
  have mp := aq.trans gap
  have two : 2 ≤ k := by
    by_contra! low
    have kk : (k:ℝ) < 2 := by exact_mod_cast low
    change A.card*q < ((B ∪ C).card:ℝ) at gap
    linarith only [s.budget,gap,mul_lt_mul_of_pos_right kk aq]
  have cut : m*((2*r*h^2:ℕ):ℝ) ≤ m^2 := by
    have mono := Nat.mul_le_mul_left (2*r) (Nat.pow_le_pow_right s.scale two)
    exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr mono) mp.le)
      (s.cost.trans (pow_le_pow_left₀ aq.le gap.le 2))
  have full : 2*m ≤ (h:ℝ)*t := by
    unfold m
    exact_mod_cast s.width
  push_cast at cut
  have sq := pow_le_pow_left₀ (show 0 ≤ 2*m by positivity) full 2
  have hp : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h from s.scale)
  have le : 2*(r:ℝ)*m ≤ (t:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (h:ℝ)^2 by positivity)
    linarith only [cut,sq,sq_nonneg m]
  unfold m at le
  rwa [card_union_of_disjoint s.strong.shore_disjoint,Nat.cast_add] at le

theorem Guard.upper_margin (g : Guard G A B C O R q β r d p x)
    (strong : Parts G A B C O q β (r+t)) :
    (t:ℝ) < (hits G B p).card - A.card*q := by
  obtain ⟨y,ym⟩ := card_pos.mp g.many_B
  have total : (C.card:ℝ) < ((hits G B p).card:ℝ)+(hits G C p).card := by
    exact_mod_cast g.other
  have many := strong.BC_degree (hits_sub ym)
  rw [Nat.cast_add] at many
  linarith only [total,g.missed ym,many,Nat.cast_nonneg (α := ℝ) r]

theorem SpineTests.small_sum (s : SpineTests G A B C O R q β r d k t h)
    (core : Tested G A B C O R q β r d) (pr : p ∈ R) (xm : x ∈ hits G A p) :
    (hits G B p).card+(hits G C p).card ≤ B.card := by
  by_contra! large
  have g := core.guarded pr xm large
  have v := g.upper_margin s.strong
  have w := g.flip.upper_margin s.strong.flip
  have excess := (mul_le_mul_of_nonneg_right v.le (Nat.cast_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_left w (lt_of_le_of_lt (Nat.cast_nonneg _) v))
  linarith only [g.path_floor core.budget,s.margin_sq,s.small,excess]

theorem SpineTests.left_payment (s : SpineTests G A B C O R q β r d k t h)
    (core : Tested G A B C O R q β r d) (pr : p ∈ R)
    (left : (α:ℝ) ≤ A.card*β) :
    (contact G A α p:ℝ) ≤ expense G A B C q p := by
  rcases lt_or_ge 0 (contact G A α p:ℝ) with high|low
  · obtain ⟨⟨x,xm⟩,cost⟩ := contact_pos high
    have small : ((hits G B p).card:ℝ)+(hits G C p).card ≤ B.card := by
      exact_mod_cast s.small_sum core pr xm
    unfold expense
    linarith only [small,cost,s.strong.side,left,le_max_right (0:ℝ)
      ((A.card:ℝ)*(1+q)-(hits G A p).card-(hits G B p).card-(hits G C p).card)]
  · exact low.trans (expense_nonneg _ _ _ _ _ _)

end Erdos917.Profile
