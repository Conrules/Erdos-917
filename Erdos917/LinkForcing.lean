import Erdos917.LinkSchedule

/-!
# Choosing a triangle and then prescribing the links of successive matchings
-/

namespace Erdos917.Avoiding
open Finset SimpleGraph EdgeRows Rooted
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {m k t : ℕ} {ε δ : ℝ}

theorem many_links [DecidableRel F.Adj] (crit : EdgeCritical G 5) (le : F ≤ G)
    (he : 0 < ε) (eq : δ = (ε/18)^3/12)
    (size : 1 < δ*Fintype.card V) (budget : (t:ℝ) ≤ δ*Fintype.card V)
    (dense : (1/4+ε)*(Fintype.card V:ℝ)^2 ≤ F.edgeFinset.card)
    (bound : MatchingBound G k) (fit : 169*(m:ℝ)*(1+k) ≤ δ^2*Fintype.card V) :
    ε*(Fintype.card V:ℝ)^3 ≤ triangleSum F (fun v a b =>
      if Two (fun S => Secure G S t m) (link F v a) (link F a b) (link F b v)
      then 1 else 0) := by
  apply le_trans (surviving_many crit le he eq size budget dense)
  refine sum_le_sum fun v _ => sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
  obtain ⟨vb,ab⟩ := mem_link.mp hb
  dsimp only [survivors]
  split
  · next h =>
    rw [if_pos (two_secure crit le ((mem_outNbr F).mp ha) ab vb.symm h bound fit)]
  split <;> norm_num

theorem prescribed_links [DecidableRel F.Adj] (crit : EdgeCritical G 5) (le : F ≤ G)
    (he : 0 < ε) (eq : δ = (ε/18)^3/12)
    (size : 1 < δ*Fintype.card V) (budget : (t:ℝ) ≤ δ*Fintype.card V)
    (dense : (1/4+ε)*(Fintype.card V:ℝ)^2 ≤ F.edgeFinset.card)
    (bound : MatchingBound G k) (fit : 169*(m:ℝ)*(1+k) ≤ δ^2*Fintype.card V) :
    ∃ v a b, F.Adj v a ∧ F.Adj a b ∧ F.Adj b v ∧
      ∀ (B : Finset V) (sets : List (Finset V)),
        (∀ S ∈ sets, S = link F v a ∨ S = link F a b) →
        B.card + 2*(m+1)*sets.length ≤ t + 2*(m+1) →
        Schedule G m B sets := by
  have np : 0 < (Fintype.card V:ℝ) := by
    by_contra! bad
    have dp : 0 ≤ δ := by rw [eq]; positivity
    linarith only [size,mul_nonpos_of_nonneg_of_nonpos dp bad]
  have ex : 0 < triangleSum F (survivors G F t (δ^2*Fintype.card V)) :=
    lt_of_lt_of_le (by positivity) (surviving_many crit le he eq size budget dense)
  obtain ⟨v,a,b,va,ab,bv,h⟩ := resistant_triangle ex
  have pair : ∃ x y z, F.Adj x y ∧ F.Adj y z ∧ F.Adj z x ∧
      Secure G (link F x y) t m ∧ Secure G (link F y z) t m := by
    rcases two_secure crit le va ab bv h bound fit with p | p | p
    · exact ⟨v,a,b,va,ab,bv,p⟩
    · exact ⟨a,b,v,ab,bv,va,p⟩
    exact ⟨b,v,a,bv,va,ab,p⟩
  obtain ⟨x,y,z,xy,yz,zx,u,w⟩ := pair
  refine ⟨x,y,z,xy,yz,zx,?_⟩
  intro B sets allowed cost
  apply schedule_aux sets _ cost
  intro S hs
  rcases allowed S hs with rfl | rfl
  · exact u
  exact w

end Erdos917.Avoiding
