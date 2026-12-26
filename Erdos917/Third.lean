import Erdos917.Slack
import Erdos917.Core

/-!
# An asymptotic one-third bound for six-critical graphs

The bound applies when only edge deletions are required to lower the
chromatic number. This is a preliminary global bound, with an exact
gap identity available on the spanning subgraph.
-/

namespace Erdos917
open SimpleGraph

variable {V : Type*} {G F : SimpleGraph V} {k : ℕ}

theorem StrictCritical.edgeCritical (h : StrictCritical G (k+1)) :
    EdgeCritical G k := by
  have eq : G.chromaticNumber = (k : ℕ∞) + 1 := by simpa using h.1.1
  obtain ⟨ok,bad⟩ := chromaticNumber_eq_iff_colorable_not_colorable.mp eq
  refine ⟨ok,bad,?_⟩
  intro x y xy
  have lt := h.2 s(x,y) (G.mem_edgeSet.mpr xy)
  rw [eq] at lt
  exact chromaticNumber_le_iff_colorable.mp (ENat.lt_natCast_add_one_iff.mp lt)

theorem Narrow.edge_bound [Fintype V] [DecidableRel F.Adj]
    (h : Narrow G F) (crit : EdgeCritical G 5) (le : F ≤ G) :
    3 * F.edgeFinset.card ≤ Fintype.card V * (Fintype.card V + 1) := by
  have bound := (h.links crit le).arcs_bound (by norm_num)
  rw [arcs_edges F] at bound
  push_cast at bound
  have result : 3 * (F.edgeFinset.card : ℝ) ≤
      (Fintype.card V : ℝ) * (Fintype.card V + 1) := by linarith only [bound]
  exact_mod_cast result

/-- An upper bound with uniform quantifiers over all large finite vertex types. -/
theorem oneThird {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V], N ≤ Fintype.card V →
      ∀ {G : SimpleGraph V} [DecidableRel G.Adj], EdgeCritical G 5 →
        (G.edgeFinset.card : ℝ) ≤ (1/3 + ε) * Fintype.card V ^ 2 := by
  obtain ⟨N,cut⟩ := narrowApproximation he
  obtain ⟨M,hm⟩ := exists_nat_gt (1/ε)
  refine ⟨max N M,?_⟩
  intro W _ big H _ crit
  obtain ⟨K,le,narrow,count⟩ := cut (le_trans (le_max_left N M) big) crit
  let n : ℝ := Fintype.card W
  have pos : 0 ≤ n := Nat.cast_nonneg _
  have large : 1 ≤ ε * n := by
    rw [mul_comm,← div_le_iff₀ he]
    exact hm.le.trans (Nat.cast_le.mpr (le_trans (le_max_right N M) big))
  have main := (narrow.links crit le).arcs_bound (by norm_num)
  rw [arcs_edges H,Nat.cast_mul,Nat.cast_ofNat] at count
  unfold n at *
  linarith only [main,count,mul_le_mul_of_nonneg_right large pos,pos]

/-- Specialization to the criticality condition in the numbered problem. -/
theorem strict_oneThird {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      StrictCritical G 6 → (G.edgeFinset.card : ℝ) ≤ (1/3 + ε) * n ^ 2 := by
  obtain ⟨N,upper⟩ := oneThird he
  refine ⟨N,?_⟩
  intro n hn H _ crit
  have c : EdgeCritical H 5 := StrictCritical.edgeCritical (k := 5) crit
  simpa only [Fintype.card_fin] using upper (V := Fin n) (by simpa only [Fintype.card_fin]) c

end Erdos917
