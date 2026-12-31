import Erdos917.RegionRates

/-!
# Removing the coloring hypothesis from the high minimum degree reduction
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}
  {F : V → V → V → Fin 5} {R : V → V → Prop} {n e μ : ℕ}
  {a δ η ζ : ℝ}

/-- The cost is measured in vertices of the full critical graph.
The minimum degree test and the three-coloring refer to the same original graph. -/
theorem quantitative_trim [Fintype V] (crit : EdgeCritical G 5)
    (low : MatchingBound G μ) (pos : 0 < a) (small : a ≤ 1/100)
    (big : 1 ≤ rate a*Fintype.card V)
    (few : 30*(μ:ℝ) ≤ rate a ^ 4 * Fintype.card V)
    (margin : ∀ x ∈ S, (S.card:ℝ)/2 + 80*a*Fintype.card V ≤
      ((S.filter fun z => G.Adj z x).card:ℝ)) :
    ∃ W ⊆ S, (S.card:ℝ) ≤ W.card+3*a^2*Fintype.card V ∧ Three G W := by
  obtain ⟨b,c,d,k,t⟩ := choose_units pos small big
  apply t.finite crit low few
  intro x m
  have h : (S.card:ℝ)+20*(2*(d:ℝ)) ≤ 2*(nbr G S x).card := by
    have le := margin x m
    unfold nbr
    linarith only [le,t.du]
  exact_mod_cast h

theorem retain_margin (h : HighInside G S η) (pos : 0 < η)
    (sub : W ⊆ S) (room : (S.card:ℝ) ≤ W.card + η*S.card/2) :
    HighInside G W (η/2) := by
  intro x m
  have deg := h x (sub m)
  have le : ((nbr G S x).card:ℝ)+W.card ≤ S.card + (nbr G W x).card := by
    exact_mod_cast trim_nbr G x sub
  have sz : (W.card:ℝ) ≤ S.card := by exact_mod_cast card_le_card sub
  unfold nbr at le
  linarith only [deg,le,room,sz,mul_le_mul_of_nonneg_left sz pos.le]

theorem trim_large [Fintype V] (crit : EdgeCritical G 5)
    (low : MatchingBound G μ) (pos : 0 < a) (small : a ≤ 1/100)
    (big : 1 ≤ rate a*Fintype.card V)
    (few : 30*(μ:ℝ) ≤ rate a ^ 4 * Fintype.card V)
    (h : HighInside G S η) (hp : 0 < η)
    (length : 80*a*Fintype.card V ≤ η*S.card) :
    ∃ W ⊆ S, (S.card:ℝ) ≤ W.card+3*a^2*Fintype.card V ∧
      Three G W ∧ HighInside G W (η/2) := by
  have margin (x : V) (m : x ∈ S) :
      (S.card:ℝ)/2 + 80*a*Fintype.card V ≤ ((S.filter fun z => G.Adj z x).card:ℝ) := by
    linarith only [length,h x m]
  obtain ⟨W,sub,cost,col⟩ := quantitative_trim crit low pos small big few margin
  refine ⟨W,sub,cost,col,retain_margin h hp sub ?_⟩
  have an : 3*a^2 ≤ 40*a := by nlinarith only [small,pos]
  linarith only [cost,length,mul_le_mul_of_nonneg_right an
    (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]

/-- Uniform over all induced regions, including ones that are small relative to the host. -/
theorem trim_critical (hp : 0 < η) (zp : 0 < ζ) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V], N ≤ Fintype.card V →
      ∀ (G : SimpleGraph V), EdgeCritical G 5 →
      ∀ μ : ℕ, (μ:ℝ) ≤ γ*Fintype.card V → MatchingBound G μ →
      ∀ S : Finset V, HighInside G S η →
        ∃ W ⊆ S, (S.card:ℝ) ≤ W.card+ζ*Fintype.card V ∧
          Three G W ∧ HighInside G W (η/2) := by
  let a := min (1/100) (min (η*ζ/80) (ζ/3))
  have pos : 0 < a := by unfold a; positivity
  have small : a ≤ 1/100 := min_le_left _ _
  have len : 80*a ≤ η*ζ := by
    have l : a ≤ η*ζ/80 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith only [l]
  have bill : 3*a^2 ≤ ζ := by
    have l : a ≤ ζ/3 := le_trans (min_le_right _ _) (min_le_right _ _)
    nlinarith only [l,small,pos]
  have rp := rate_pos pos
  obtain ⟨N,hn⟩ := exists_nat_gt (1/rate a)
  refine ⟨rate a ^ 4/30,by positivity,N,?_⟩
  intro V _ hn' G crit μ sim low S h
  let n := Fintype.card V
  have big : 1 ≤ rate a*n := by
    rw [mul_comm,← div_le_iff₀ rp]
    exact hn.le.trans (Nat.cast_le.mpr hn')
  have few : 30*(μ:ℝ) ≤ rate a ^ 4 * Fintype.card V := by linarith only [sim]
  by_cases enough : ζ*(n:ℝ) ≤ S.card
  · have length : 80*a*n ≤ η*S.card := by
      linarith only [mul_le_mul_of_nonneg_left enough hp.le,
        mul_le_mul_of_nonneg_right len (Nat.cast_nonneg (α := ℝ) n)]
    obtain ⟨W,sub,cost,col,hi⟩ := trim_large crit low pos small big few h hp length
    exact ⟨W,sub,cost.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right bill (Nat.cast_nonneg (Fintype.card V))) _),col,hi⟩
  · refine ⟨∅,empty_subset _,?_,⟨fun _ => 0,?_⟩,?_⟩
    · simpa [n] using (lt_of_not_ge enough).le
    · exact fun x m => (notMem_empty x m).elim
    · exact fun x m => (notMem_empty x m).elim

end Erdos917.Region
