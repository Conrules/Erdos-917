import Erdos917.GridTests
import Erdos917.Core

/-!
# Preserving all three parts in a strict critical graph

The exceptional pairs of the grid scheme are essential edges. Project
the grid and both other parts into a critical core. They remain disjoint
and injectively indexed, and the values of every prescribed deletion
map on their vertices are preserved.
-/

namespace Erdos917
open SimpleGraph

/-- Three complete cross pairs, with deletion maps controlled on the
opposite part. A spare vertex in each of the first two parts will be
used to obtain the common six-coloring. -/
structure Triple {n : ℕ} (G : SimpleGraph (Fin n)) (A I : Type) where
  x : I → Fin n
  y : I → Fin n
  z : A → Fin n
  xi : Function.Injective x
  yi : Function.Injective y
  zi : Function.Injective z
  xy : ∀ i j, G.Adj (x i) (y j)
  xz : ∀ i a, G.Adj (x i) (z a)
  yz : ∀ j a, G.Adj (y j) (z a)
  delXY : ∀ i j, ∃ f : Fin n → Fin 5, ProperOff G (x i) (y j) f ∧
    (∀ a, f (z a) = 0) ∧ (∀ u, u ≠ i → f (x u) = 1) ∧ (∀ v, v ≠ j → f (y v) = 2)
  delXZ : ∀ i a, ∃ f : Fin n → Fin 5, ProperOff G (x i) (z a) f ∧ ∀ j, f (y j) = 2
  delYZ : ∀ j a, ∃ f : Fin n → Fin 5, ProperOff G (y j) (z a) f ∧ ∀ i, f (x i) = 1

namespace Grid
open Site Outcome

variable {R I : Type} [Nonempty I] {n m : ℕ}

/-- The three parts survive in any embedded critical core of the
augmented grid. -/
theorem triple_of_core (p : I → R) (e : Fin m ≃ I ⊕ I)
    (K : Core ((paths p e).attach (scheme R I)).graph n) :
    Nonempty (Triple K.graph (R × R) I) := by
  let s := (paths p e).attach (scheme R I)
  let v (x : Site R I) : Tests.Space (Site R I) Check m := Tests.site x
  let r (x : Site R I) := K.project (v x)
  have keep (d : Outcome R I) :
      K.into (r (target d).1) = v (target d).1 ∧
      K.into (r (target d).2) = v (target d).2 ∧
      K.graph.Adj (r (target d).1) (r (target d).2) :=
    K.keep ((paths p e).retains _ retains d) (colorable_delete_iff.mpr ⟨_,s.properOff d⟩)
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have leftEq (i : I) : K.into (r (left i)) = v (left i) := (keep (lr i i₀)).1
  have rightEq (j : I) : K.into (r (right j)) = v (right j) := (keep (lr i₀ j)).2.1
  have cellEq (a b : R) : K.into (r (cell a b)) = v (cell a b) := (keep (al a b i₀)).1
  let f (d : Outcome R I) := s.paint d ∘ K.into
  have offMap (d : Outcome R I) :
      ProperOff K.graph (r (target d).1) (r (target d).2) (f d) :=
    (s.properOff d).pull K.into K.sub (keep d).1 (keep d).2.1
  have atLeft (d : Outcome R I) (i : I) : f d (r (left i)) = paint d (left i) := by
    unfold f
    rw [Function.comp_apply, leftEq]
    rfl
  have atRight (d : Outcome R I) (j : I) : f d (r (right j)) = paint d (right j) := by
    unfold f
    rw [Function.comp_apply, rightEq]
    rfl
  have atCell (d : Outcome R I) (a b : R) : f d (r (cell a b)) = paint d (cell a b) := by
    unfold f
    rw [Function.comp_apply, cellEq]
    rfl
  refine ⟨⟨fun i => r (left i),fun j => r (right j),fun a => r (cell a.1 a.2),
    ?_,?_,?_,fun i j => (keep (lr i j)).2.2,
    fun i a => (keep (al a.1 a.2 i)).2.2.symm,
    fun j a => (keep (ar a.1 a.2 j)).2.2.symm,?_,?_,?_⟩⟩
  · intro i j h
    exact Site.left.inj (Tests.site_injective
      ((leftEq i).symm.trans ((congrArg K.into h).trans (leftEq j))))
  · intro i j h
    exact Site.right.inj (Tests.site_injective
      ((rightEq i).symm.trans ((congrArg K.into h).trans (rightEq j))))
  · rintro ⟨a,b⟩ ⟨c,d⟩ h
    have eq : (cell a b : Site R I) = cell c d :=
      Tests.site_injective ((cellEq a b).symm.trans ((congrArg K.into h).trans (cellEq c d)))
    exact Prod.ext (Site.cell.inj eq).1 (Site.cell.inj eq).2
  · intro i j
    refine ⟨f (lr i j),offMap _,?_,?_,?_⟩
    · intro a
      rw [atCell]
      rfl
    · intro u hu
      rw [atLeft]
      simp [paint,hu]
    · intro v hv
      rw [atRight]
      simp [paint,hv]
  · rintro i ⟨a,b⟩
    refine ⟨f (al a b i),(offMap _).flip,?_⟩
    intro j
    rw [atRight]
    rfl
  · rintro j ⟨a,b⟩
    refine ⟨f (ar a b j),(offMap _).flip,?_⟩
    intro i
    rw [atLeft]
    rfl

/-- The quantitative form with arbitrary finite index sets. -/
theorem exists_triple [Fintype R] [Fintype I] {p : I → R} (hp : Function.Surjective p) :
    ∃ n ≤ Fintype.card R ^ 2 + 22 * Fintype.card I + 2 * Fintype.card R + 10,
      ∃ G : SimpleGraph (Fin n), StrictCritical G 6 ∧ EdgeCritical G 5 ∧
        Nonempty (Triple G (R × R) I) := by
  let m := Fintype.card (I ⊕ I)
  let e : Fin m ≃ I ⊕ I := (Fintype.equivFin _).symm
  let s := (paths p e).attach (scheme R I)
  have bad : ¬ s.graph.Colorable 5 := (obstruction hp e).1
  obtain ⟨n,hn,⟨K⟩⟩ := exists_core bad
  refine ⟨n,hn.trans_eq ?_,K.graph,K.strict,K.critical,triple_of_core p e K⟩
  rw [Tests.card_space, card_site, card_check]
  unfold m
  rw [Fintype.card_sum]
  ring

end Grid
end Erdos917
