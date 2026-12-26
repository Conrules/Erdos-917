import Erdos917.Family
import Erdos917.TripleColors
import Erdos917.Fibers
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Counterexample to the ordered triangle test

The auxiliary hypothesis H1 in the R3 reduction of problem 917(ii)
would give a small degree sum in the **first two** positions of a
monochromatic ordered triangle family with three large fibers. Below
we disprove that hypothesis at the fixed tolerance 1/128.

This does not disprove the conditional reduction or the original
extremal conjecture. The constructed graphs are not required to have
edge density above one quarter.

Reference for the precise test:
[open-math-agents R3, lines 31–46](https://github.com/lefttosolve2/open-math-agents/blob/efa65011918a30565e3afcf9e2b2f982f4db8e89/reductions/Erdos917.erdos_917.parts.ii.R3.lean#L31-L46).
-/

namespace Erdos917
open SimpleGraph Finset

/-- The local conclusion and its hypotheses for one graph and one
tolerance. The order of the three triangle positions is significant. -/
def TriangleTest (δ : ℝ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  ∀ (c : Fin n → Fin 6) (w : Fin n → Fin n → Fin n → Fin 5),
    (∀ a b, G.Adj a b → c a ≠ c b) →
    (∀ u v a b, G.Adj u v → G.Adj a b → s(a,b) ≠ s(u,v) → w u v a ≠ w u v b) →
    ∀ T : Finset ((Fin n × Fin n) × Fin n), T.Nonempty →
    (∀ z ∈ T, G.Adj z.1.1 z.1.2 ∧ G.Adj z.1.1 z.2 ∧ G.Adj z.1.2 z.2) →
    (∀ z ∈ T, ∀ z' ∈ T,
      (c z.1.1,c z.1.2,c z.2,w z.1.1 z.1.2 z.2,w z.1.1 z.2 z.1.2,w z.1.2 z.2 z.1.1) =
      (c z'.1.1,c z'.1.2,c z'.2,w z'.1.1 z'.1.2 z'.2,w z'.1.1 z'.2 z'.1.2,w z'.1.2 z'.2 z'.1.1)) →
    (∀ z ∈ T,
      δ * n ≤ (T.filter fun v => v.1 = z.1).card ∧
      δ * n ≤ (T.filter fun v => (v.1.1,v.2) = (z.1.1,z.2)).card ∧
      δ * n ≤ (T.filter fun v => (v.1.2,v.2) = (z.1.2,z.2)).card) →
    ∃ z ∈ T, (G.degree z.1.1 : ℝ) + G.degree z.1.2 ≤ (1 + δ) * n

/-- The proposed eventual statement, using the expanded criticality
conditions from the formal-conjectures problem. -/
def OrderedTriangleHypothesis : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    StrictCritical G 6 → TriangleTest δ G

/-- A tripartite configuration suffices to violate the test. -/
theorem Triple.fails_test {A I : Type} [Fintype A] [Fintype I] [Nonempty A] [Nonempty I]
    {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (T : Triple G A (Option I)) (crit : EdgeCritical G 5)
    {δ : ℝ} (ha : δ * n ≤ Fintype.card A) (hi : δ * n ≤ Fintype.card I)
    (big : (1 + δ) * n < 2 * (Fintype.card A : ℝ)) : ¬ TriangleTest δ G := by
  intro test
  obtain ⟨c,hc,hx,hy,hz⟩ := T.commonColor
  obtain ⟨w,hw,wxy,wxz,wyz⟩ := T.commonMaps crit
  have triangles (v) (hv : v ∈ T.triangles) :
      G.Adj v.1.1 v.1.2 ∧ G.Adj v.1.1 v.2 ∧ G.Adj v.1.2 v.2 := by
    obtain ⟨i,j,a,rfl⟩ := T.from_triangle hv
    exact ⟨T.xy _ _,T.xz _ _,T.yz _ _⟩
  have pattern (v) (hv : v ∈ T.triangles) :
      (c v.1.1,c v.1.2,c v.2,w v.1.1 v.1.2 v.2,w v.1.1 v.2 v.1.2,w v.1.2 v.2 v.1.1) =
      (1,2,0,0,2,1) := by
    obtain ⟨i,j,a,rfl⟩ := T.from_triangle hv
    simp only [Triple.tri,hx,hy,hz,wxy,wxz,wyz]
  have thick (v) (hv : v ∈ T.triangles) :
      δ * n ≤ (T.triangles.filter fun u => u.1 = v.1).card ∧
      δ * n ≤ (T.triangles.filter fun u => (u.1.1,u.2) = (v.1.1,v.2)).card ∧
      δ * n ≤ (T.triangles.filter fun u => (u.1.2,u.2) = (v.1.2,v.2)).card := by
    obtain ⟨p,q,r⟩ := T.fibers v hv
    exact ⟨ha.trans (Nat.cast_le.mpr p),hi.trans (Nat.cast_le.mpr q),hi.trans (Nat.cast_le.mpr r)⟩
  obtain ⟨v,hv,small⟩ := test c w hc hw T.triangles T.triangles_nonempty triangles
    (fun u hu v hv => (pattern u hu).trans (pattern v hv).symm) thick
  obtain ⟨dx,dy⟩ := T.degrees v hv
  have large := add_le_add (Nat.cast_le (α := ℝ) |>.mpr dx) (Nat.cast_le (α := ℝ) |>.mpr dy)
  rw [two_mul] at big
  exact big.not_ge (large.trans small)

open Grid in
/-- Arbitrarily large counterexamples at a single positive tolerance. -/
theorem triangleCounterexample (N : ℕ) :
    ∃ n ≥ N, ∃ (G : SimpleGraph (Fin n)) (d : DecidableRel G.Adj),
      StrictCritical G 6 ∧ ¬ @TriangleTest (1/128) n G d := by
  classical
  let t := N + 1
  have ht : 0 < t := Nat.succ_pos _
  let _ := board_nonempty ht
  let _ := side_nonempty ht
  obtain ⟨n,lo,hi,G,strict,crit,⟨T⟩⟩ := family t ht
  have large : N ≤ n := by
    unfold t at lo
    nlinarith
  have up : (n : ℝ) ≤ 1824 * (t : ℝ) ^ 2 := by exact_mod_cast hi
  have pos : (0 : ℝ) < (t : ℝ) ^ 2 := by positivity
  refine ⟨n,large,G,inferInstance,strict,T.fails_test crit ?_ ?_ ?_⟩
  · rw [card_board]
    push_cast
    linarith
  · rw [card_side]
    push_cast
    linarith
  · rw [card_board]
    push_cast
    linarith

/-- The ordered triangle hypothesis R3.H1 is false. -/
theorem not_orderedTriangleHypothesis : ¬ OrderedTriangleHypothesis := by
  intro h
  obtain ⟨N,claim⟩ := h (1/128) (by norm_num)
  obtain ⟨n,hn,G,dec,crit,bad⟩ := triangleCounterexample N
  exact bad (@claim n hn G dec crit)

end Erdos917
