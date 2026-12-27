import Erdos917.RootedAbundant

/-!
# A triangle with three private sets satisfying cyclic product inequalities
-/

namespace Erdos917.Rooted
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {w ε : ℝ}

omit [Fintype V] in
theorem some_pos {S : Finset V} {f : V → ℝ} (pos : 0 < ∑ v ∈ S, f v) :
    ∃ v ∈ S, 0 < f v := by
  by_contra! neg
  exact (not_le.mpr pos) (sum_nonpos neg)

theorem triangle_witness (pos : 0 < triangleSum F (keep G F w)) :
    ∃ v a y, F.Adj v a ∧ F.Adj a y ∧ F.Adj y v ∧ passes G F w v a y := by
  unfold triangleSum at pos
  obtain ⟨v,_,pv⟩ := some_pos pos
  obtain ⟨a,ha,pa⟩ := some_pos pv
  obtain ⟨y,hy,py⟩ := some_pos pa
  obtain ⟨vy,ay⟩ := mem_link.mp hy
  refine ⟨v,a,y,(mem_outNbr F).mp ha,ay,vy.symm,?_⟩
  by_contra h
  rw [keep,if_neg h] at py
  exact lt_irrefl _ py

theorem required_triangle [DecidableRel F.Adj] (crit : EdgeCritical G 5) (le : F ≤ G)
    (pos : 0 < ε) (np : 0 < Fintype.card V)
    (dense : (1/4+ε)*(Fintype.card V : ℝ)^2 ≤ F.edgeFinset.card) :
    ∃ v a y, F.Adj v a ∧ F.Adj a y ∧ F.Adj y v ∧
      passes G F (ε^3*Fintype.card V) v a y := by
  have ep : 0 < (F.edgeFinset.card : ℝ) := lt_of_lt_of_le (by positivity) dense
  exact triangle_witness (lt_of_lt_of_le (by positivity) (abundant crit le pos np dense))

theorem three_sets {v a y : V} (h : passes G F w v a y) :
    ∃ A B C : Finset V, A ⊆ link F v a ∧ B ⊆ link F a y ∧ C ⊆ link F y v ∧
      Private (traces G id id) A ∧ Private (traces G id id) B ∧ Private (traces G id id) C ∧
      w < (A.card+2:ℝ)*(B.card+2:ℝ) ∧ w < (B.card+2:ℝ)*(C.card+2:ℝ) ∧
      w < (C.card+2:ℝ)*(A.card+2:ℝ) := by
  obtain ⟨A,sa,pa,ea⟩ := width_attained G (link F v a)
  obtain ⟨B,sb,pb,eb⟩ := width_attained G (link F a y)
  obtain ⟨C,sc,pc,ec⟩ := width_attained G (link F y v)
  refine ⟨A,B,C,sa,sb,sc,pa,pb,pc,?_⟩
  rw [ea,eb,ec]
  unfold passes at h
  rw [edgeScale_swap G F a v,edgeScale_swap G F y a,edgeScale_swap G F v y] at h
  exact ⟨h.2.1,h.2.2,h.1⟩

end Erdos917.Rooted
