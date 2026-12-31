import Erdos917.Bridge
import Erdos917.Matching

/-!
# Two principal colors at an endpoint of a deleted edge
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {A B C O : Finset V} {x y : V}
  {f : V → Fin 5} {r μ g : ℕ}

/-- Neighbors in one of the three parts of the core. -/
noncomputable def near (G : SimpleGraph V) (A : Finset V) (y : V) : Finset A :=
  univ.filter fun x => G.Adj x.val y

theorem near_iff {u : A} : u ∈ near G A y ↔ G.Adj u.val y := by simp [near]

/-- Color 4 is the conflict color. The usual labels 1, 2, 3 for the
three main colors are written as 0, 1, 2 in Fin 5. -/
structure View (G : SimpleGraph V) (A B C : Finset V) (r : ℕ)
    (x y : V) (f : V → Fin 5) : Prop where
  proper : ProperOff G x y f
  conflict : f x = 4
  row : ∀ u ∈ A, f u ≠ 1 ∧ f u ≠ 2
  first : ((near G A y).filter (fun z => f z.val ≠ 0)).card ≤ r
  second : ((near G B x).filter (fun z => f z.val ≠ 1 ∧ f z.val ≠ 2)).card ≤ r
  third : ((near G C y).filter (fun z => f z.val ≠ 2)).card ≤ r

/-- A neighbor outside an exceptional trace. -/
theorem shared {X : Type*} [Fintype X] {P Q : Finset X} {R : X → Prop} [DecidablePred R]
    (small : (P.filter R).card ≤ r)
    (many : Fintype.card X + r < P.card + Q.card) :
    ∃ v ∈ Q, v ∈ P ∧ ¬R v := by
  by_contra! h
  have e : P ∩ Q ⊆ P.filter R := by
    intro v hv
    obtain ⟨hp,hq⟩ := mem_inter.mp hv
    exact mem_filter.mpr ⟨hp,h v hq hp⟩
  have a := (card_le_card e).trans small
  have b := card_le_univ (P ∪ Q)
  have c := card_union_add_card_inter P Q
  omega

theorem View.no_other (c : View G A B C r x y f)
    {i : Fin 5} (diff : f x ≠ i) {u v : V}
    (uv : G.Adj u v) (hv : f v = i) : f u ≠ i := by
  intro hu
  have e := c.proper uv (hu.trans hv.symm)
  rcases Sym2.eq_iff.mp e with a|a
  · exact diff (a.1 ▸ hu)
  · exact diff (a.2 ▸ hv)

end Erdos917.Profile
