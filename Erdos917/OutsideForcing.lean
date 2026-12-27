import Erdos917.OutsideLimit

/-!
# Forcing matchings with both endpoints outside a prescribed set
-/

namespace Erdos917.Avoiding
open Finset SimpleGraph EdgeRows Rooted
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {B : Finset V} {k m : ℕ}

theorem matching_restrict {D : Type*} {f g : D → V} :
    InducedMatching (without G B) f g ↔
      InducedMatching G f g ∧ ∀ i, f i ∉ B ∧ g i ∉ B := by
  constructor
  · intro t
    have off (i : D) : f i ∉ B ∧ g i ∉ B := ((t.cross i i).mpr rfl).2
    refine ⟨⟨fun i j e => t.left i j ⟨e,(off i).1,(off j).1⟩,
      fun i j e => t.right i j ⟨e,(off i).2,(off j).2⟩,?_⟩,off⟩
    exact fun i j => ⟨fun e => (t.cross i j).mp ⟨e,(off i).1,(off j).2⟩,
      fun e => ((t.cross i j).mpr e).1⟩
  rintro ⟨t,off⟩
  exact ⟨fun i j e => t.left i j e.1,fun i j e => t.right i j e.1,
    fun i j => ⟨fun e => (t.cross i j).mp e.1,
      fun eq => ⟨(t.cross i j).mpr eq,(off i).1,(off j).2⟩⟩⟩

theorem hereditary_bound (h : MatchingBound G k) (B : Finset V) :
    MatchingBound (without G B) k :=
  fun i f g t => h i f g (matching_restrict.mp t).1

theorem outside_matching [Fintype V] [Nonempty V] [DecidableRel G.Adj]
    (crit : EdgeCritical G 5) (high : MatchingBound G k)
    {ε δ : ℝ} (pos : 0 < ε) (dp : 0 < δ) (eq : δ = (ε/4)^3/8)
    (size : 2 < δ*Fintype.card V)
    (few : (B.card:ℝ) ≤ δ*Fintype.card V)
    (allow : (B.card:ℝ) ≤ ε/4*Fintype.card V)
    (small : (m:ℝ)*(1+k) ≤ δ^2/900*Fintype.card V)
    (dense : (1/4+ε)*(Fintype.card V:ℝ)^2 ≤ G.edgeFinset.card) :
    ∃ i, m < i ∧ ∃ f g : Fin i → V, InducedMatching G f g ∧
      ∀ j, f j ∉ B ∧ g j ∉ B := by
  have no : ¬ MatchingBound (without G B) m :=
    fun h => (not_lt.mpr dense) (finite_upper crit h high pos dp eq size few allow small)
  unfold MatchingBound at no
  push Not at no
  obtain ⟨i,f,g,hm,hi⟩ := no
  exact ⟨i,hi,f,g,matching_restrict.mp hm⟩

end Erdos917.Avoiding
