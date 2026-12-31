import Erdos917.ProfileColors

/-!
# Why the second list of witnesses shrinks on columns of large degree
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {A B C O : Finset V} {x y : V}
  {f : V → Fin 5} {r μ g : ℕ}
  {seen large : B → Prop} {b : B} {a : A}

/-- These strict degree comparisons leave room for r exceptions.
A and B are the shores, C supplies the centers, and O is the outside. -/
structure Layout (G : SimpleGraph V) (A B C O : Finset V) (r : ℕ)
    (seen large : B → Prop) : Prop where
  separate : ∀ y : B, y.val ∉ A
  left : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v
  right : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v
  cover : ∀ v, v ∈ A ∨ v ∈ B ∨ v ∈ C ∨ v ∈ O
  common : ∀ y : B, seen y → ∀ v ∈ B ∪ C,
    A.card+r < (near G A y.val).card+(near G A v).card
  far : ∀ y : B, large y → ∀ v ∈ B,
    C.card+r < (near G C y.val).card+(near G C v).card
  cross : ∀ x : A, ∀ v ∈ C,
    B.card+r < (near G B x.val).card+(near G B v).card

theorem View.avoids_zero (c : View G A B C r a.val b.val f)
    (s : Layout G A B C O r seen large) (hb : seen b)
    (v : V) (hv : v ∈ B ∪ C) : f v ≠ 0 := by
  have many := s.common b hb v hv
  rw [← Fintype.card_coe] at many
  obtain ⟨z,hz,_,ok⟩ := shared (R := fun u : A => f u.val ≠ 0) c.first many
  exact c.no_other (by rw [c.conflict]; decide) (near_iff.mp hz).symm (not_not.mp ok)

theorem View.avoids_two (c : View G A B C r a.val b.val f)
    (s : Layout G A B C O r seen large) (hb : large b)
    (v : V) (hv : v ∈ B) : f v ≠ 2 := by
  have many := s.far b hb v hv
  rw [← Fintype.card_coe] at many
  obtain ⟨z,hz,_,ok⟩ := shared (R := fun u : C => f u.val ≠ 2) c.third many
  exact c.no_other (by rw [c.conflict]; decide) (near_iff.mp hz).symm (not_not.mp ok)

theorem View.avoids_one (c : View G A B C r a.val b.val f)
    (s : Layout G A B C O r seen large) (hb : large b)
    (v : V) (hv : v ∈ C) : f v ≠ 1 := by
  have many := s.cross a v hv
  rw [← Fintype.card_coe] at many
  obtain ⟨z,hz,_,ok⟩ := shared (R := fun u : B => f u.val ≠ 1 ∧ f u.val ≠ 2) c.second many
  have one : f z.val = 1 := by
    by_contra h
    exact ok ⟨h,c.avoids_two s hb z.val z.property⟩
  exact c.no_other (by rw [c.conflict]; decide) (near_iff.mp hz).symm one

end Erdos917.Profile
