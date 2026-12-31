import Erdos917.RegionDegrees
import Erdos917.ProfileRename

/-!
# A simultaneous test on any prescribed finite set of vertices
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}

/-- The two principal pairs have been oriented. Color 4 is reserved for
the single conflict and color 2 belongs to both pairs. -/
structure Dye (G : SimpleGraph V) (x y : V) (r : ℕ) (f : V → Fin 5) : Prop where
  proper : ProperOff G x y f
  first : f x = 4
  last : f y = 4
  left : Tints G x f r {1,2}
  right : Tints G y f r {0,2}

def Test (G : SimpleGraph V) (x y : V) (f : V → Fin 5) (z : V) : Prop :=
  z ≠ x → z ≠ y →
    (G.Adj z x → f z = 1 ∨ f z = 2) ∧ (G.Adj z y → f z = 0 ∨ f z = 2)

def Works (G : SimpleGraph V) (x y : V) (r : ℕ) (W : Finset V) : Prop :=
  G.Adj x y → ∃ f, Dye G x y r f ∧ ∀ z ∈ W, Test G x y f z

/-- Each compatible pair has at most b exceptions in the remaining coordinate.
The same deletion coloring works at every point of W. -/
structure Zone (G : SimpleGraph V) (U : Finset V) (L : V → V → Prop)
    (r b d : ℕ) : Prop where
  deep : Deep G U d
  positive : 0 < b
  small : 1000*b ≤ d
  rare : r ≤ b
  refl : ∀ x ∈ U, L x x
  symm : ∀ x y, L x y → L y x
  few : ∀ x ∈ U, tally U (fun z => ¬ L x z) ≤ b
  access : ∀ x ∈ U, ∀ W ⊆ U, (∀ z ∈ W, L x z) →
    tally U (fun t => ¬ Works G x t r W) ≤ (W.card+1)*b

theorem Zone.pick (h : Zone G U L r b d) (xm : x ∈ U) (sub : W ⊆ U)
    (ok : ∀ z ∈ W, L x z) (st : S ⊆ nbr G U x)
    (big : (W.card+1)*b < S.card) :
    ∃ y ∈ S, ∃ f, Dye G x y r f ∧ ∀ z ∈ W, Test G x y f z := by
  have le := (tally_mono (p := fun t => ¬ Works G x t r W)
    (st.trans (nbr_sub _ _ _)) (fun _ _ a => a)).trans (h.access x xm W sub ok)
  obtain ⟨y,ys,yy⟩ := select (le.trans_lt big)
  exact ⟨y,ys,not_not.mp yy (mem_nbr.mp (st ys)).2.symm⟩

theorem Zone.color (h : Zone G U L r b d) (xm : x ∈ U) :
    ∃ y, ∃ f, Dye G x y r f := by
  obtain ⟨y,_,f,col,_⟩ := h.pick xm (empty_subset U)
    (fun z m => (notMem_empty z m).elim) (Subset.refl _) (by
      simp only [card_empty,zero_add,one_mul]
      have := h.deep.many xm
      have := h.positive
      have := h.small
      omega)
  exact ⟨y,f,col⟩

theorem Dye.diff (p : Dye G x y r f) (uv : G.Adj u v) (ne : f u ≠ 4) :
    f u ≠ f v :=
  different p.proper u v uv (by rw [p.first]; exact ne) (p.last.trans p.first.symm)

end Erdos917.Region
