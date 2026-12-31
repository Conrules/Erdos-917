import Erdos917.DrawMatch
import Erdos917.CrossingAbundance

/-!
# Symmetry of the private column test
-/

namespace Erdos917.Selector
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Avoiding EdgeRows Rooted TraceFit

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {X Y B : Finset V}
  {P Q : V → V → Prop} {m k r s t : ℕ} {L K D δ ε : ℝ}

omit [Fintype V] in
theorem sole_sym {x z y : V} (h : SolePair G Y x z y) : SolePair G Y z x y := by
  obtain ⟨u,a,b,q,m,only⟩ := h
  exact ⟨u,b,a,q,m,fun w hw zw xw => only w hw xw zw⟩

omit [Fintype V] in
theorem clashes_sym (G : SimpleGraph V) (Y : Finset V) (x z : V) :
    Draw.clashes G Y x z = Draw.clashes G Y z x := by
  by_cases e : x = z
  · rw [e]
  rw [Draw.clashes,Draw.clashes,if_neg e,if_neg (Ne.symm e)]
  exact filter_congr fun _ _ => ⟨sole_sym,sole_sym⟩

/-- All nonempty tuples are covered, including tuples with repeated columns. -/
theorem all_samples (a : Residual G X P m) (Y : Finset V) :
    ∀ t : ℕ, 1 ≤ t → Draw.Capacity (Draw.eligible G X Y P) (Draw.clashes G Y)
      (Fin t) (m:ℝ) :=
  fun _ ht => Draw.private_samples a Y ⟨0,ht⟩

end

end Erdos917.Selector
