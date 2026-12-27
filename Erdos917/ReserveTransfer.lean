import Erdos917.ReserveProgram

/-!
# From the private-matching rows to a density theorem

The approximation screens the original edges before the greedy
triangle is chosen. A fixed minimum order of sixty handles all
small shores simultaneously.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

universe u

def ScreenedTriangleCost (D : ℝ) : Prop :=
  ∀ {V : Type u} [Fintype V] {G F : SimpleGraph V} {a b c : V}, GreedyTriangle F a b c →
    EdgeCritical G 5 → Screened G F → 60 ≤ (Fintype.card V : ℝ) →
      D * (Fintype.card V : ℝ)^2 ≤ totalCost F 4

theorem ScreenedTriangleCost.arcs {D : ℝ} (hcost : ScreenedTriangleCost.{u} D) (half : D ≤ 0.5)
    {V : Type u} [Fintype V] {G F : SimpleGraph V} (scr : Screened G F)
    (crit : EdgeCritical G 5) (big : 60 ≤ (Fintype.card V : ℝ)) :
    ((Erdos917.arcs F).card : ℝ) ≤ (1-D) * (Fintype.card V : ℝ)^2 + 4 * Fintype.card V := by
  have pos : 0 < (Fintype.card V : ℝ) := by linarith only [big]
  have main : D * (Fintype.card V : ℝ)^2 ≤ totalCost F 4 := by
    rcases lt_or_ge (totalCost F 4) (0.5 * (Fintype.card V : ℝ)^2) with low | enough
    · obtain ⟨a,b,c,h⟩ := greedy_triangle F pos low
      exact hcost h crit scr big
    exact (mul_le_mul_of_nonneg_right half (sq_nonneg _)).trans enough
  rw [totalCost_eq] at main
  linarith only [main]

theorem ScreenedTriangleCost.density {D c ε : ℝ} (hcost : ScreenedTriangleCost.{u} D)
    (half : D ≤ 0.5) (coef : 1-D ≤ 2*c) (he : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V], N ≤ Fintype.card V →
      ∀ {G : SimpleGraph V} [DecidableRel G.Adj], EdgeCritical G 5 →
        (G.edgeFinset.card : ℝ) < (c + ε) * Fintype.card V ^ 2 := by
  obtain ⟨N,cut⟩ := screenedApproximation he
  obtain ⟨M,hm⟩ := exists_nat_gt (5/ε)
  refine ⟨max N (max M 60),?_⟩
  intro V _ hn G _ crit
  obtain ⟨F,scr,count⟩ := cut (le_trans (le_max_left N _) hn) crit
  have lower := le_trans (le_max_right N (max M 60)) hn
  have big : 60 ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast le_trans (le_max_right M 60) lower
  have enough : 5 ≤ ε * Fintype.card V := by
    rw [mul_comm,← div_le_iff₀ he]
    exact hm.le.trans (Nat.cast_le.mpr (le_trans (le_max_left M 60) lower))
  have upper := hcost.arcs half scr crit big
  rw [arcs_edges G,Nat.cast_mul,Nat.cast_ofNat] at count
  linarith only [upper,count,big,mul_le_mul_of_nonneg_right coef (sq_nonneg (Fintype.card V : ℝ)),
    mul_le_mul_of_nonneg_right enough (Nat.cast_nonneg (Fintype.card V))]

theorem ScreenedTriangleCost.strict {D c ε : ℝ} (hcost : ScreenedTriangleCost.{0} D)
    (half : D ≤ 0.5) (coef : 1-D ≤ 2*c) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      StrictCritical G 6 → (G.edgeFinset.card : ℝ) < (c + ε) * n ^ 2 := by
  obtain ⟨N,upper⟩ := hcost.density half coef he
  refine ⟨N,?_⟩
  intro n hn H _ crit
  have p : EdgeCritical H 5 := StrictCritical.edgeCritical (k := 5) crit
  simpa only [Fintype.card_fin] using upper (V := Fin n) (by simpa only [Fintype.card_fin]) p

namespace Accounts
open Slots

theorem reserved_program_cost {prices : Expanded.Prices} {k : ℕ} {D : ℝ} (proof : Expanded.Proves (Expanded.reserved prices) k)
    (lo : 0.3 ≤ D) (hi : D ≤ 0.3949) (coef : 10000*D ≤ (k : ℝ)) :
    ScreenedTriangleCost.{u} D := by
  intro V _ G F a b c h crit scr big
  rcases lt_or_ge (totalCost F 4) (0.3949*(Fintype.card V : ℝ)^2) with low | enough
  · obtain ⟨t,x,y,z,w,ok,n,C⟩ := reserved_triangle h crit scr big low
    have bound := (mul_le_mul_of_nonneg_right coef (mul_self_nonneg t.n)).trans (ok.cost proof)
    rw [n,C] at bound
    have low' : totalCost F 4 < 0.398*(Fintype.card V : ℝ)^2 := by
      linarith only [low,sq_nonneg (Fintype.card V : ℝ)]
    have pos : 0 < (Fintype.card V : ℝ) := by linarith only [big]
    linarith only [bound,h.last_bound low',pos,lo,mul_le_mul_of_nonneg_right lo pos.le]
  exact (mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans enough

end Accounts
end Erdos917
