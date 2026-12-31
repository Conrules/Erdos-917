import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Two visits to a neighborhood on a shortest odd closed walk
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {x y : V}

/-- Minimality is among closed walks with arbitrary base points. -/
structure Shortest {V : Type*} {G : SimpleGraph V} {x : V}
    (p : G.Walk x x) : Prop where
  parity : p.length % 2 = 1
  minimal : ∀ y : V, ∀ q : G.Walk y y, q.length % 2 = 1 → p.length ≤ q.length

variable {p : G.Walk x x} {i j : ℕ}

theorem shortest_of_not_two (h : ¬G.Colorable 2) :
    ∃ x : V, ∃ p : G.Walk x x, Shortest p := by
  rw [two_colorable_iff_forall_loop_even] at h
  push Not at h
  obtain ⟨x,p,odd⟩ := h
  rw [Nat.even_iff] at odd
  let P (n : ℕ) := ∃ y : V, ∃ q : G.Walk y y, q.length = n ∧ n % 2 = 1
  have ex : ∃ n, P n := ⟨p.length,x,p,rfl,by omega⟩
  obtain ⟨y,q,e,par⟩ := Nat.find_spec ex
  refine ⟨y,q,by rw [e]; exact par,?_⟩
  intro z w r
  rw [e]
  exact Nat.find_min' ex ⟨z,w,rfl,r⟩

theorem Shortest.three (a : Shortest p) : 3 ≤ p.length := by
  have := a.parity
  by_contra! low
  have e : p.length = 1 := by omega
  have h := p.adj_getVert_succ (i := 0) (by omega)
  have eq : p.getVert 1 = x := e ▸ p.getVert_length
  exact h.ne (p.getVert_zero.trans eq.symm)

theorem Shortest.arc (a : Shortest p) (ij : i < j) (jl : j < p.length)
    (hi : G.Adj y (p.getVert i)) (hj : G.Adj y (p.getVert j)) :
    p.length ≤ j-i+2 ∨ (j-i+2)%2 = 0 := by
  have last : G.Adj ((p.drop i).getVert (j-i)) y := by
    rw [Walk.drop_getVert,Nat.add_sub_of_le ij.le]
    exact hj.symm
  let q : G.Walk y y := Walk.cons hi
    (((p.drop i).take (j-i)).append (Walk.cons last Walk.nil))
  have len : q.length = j-i+2 := by
    simp only [q,Walk.length_cons,Walk.length_append,Walk.take_length,
      Walk.drop_length,Walk.length_nil]
    omega
  by_cases h : (j-i+2)%2 = 0
  · exact .inr h
  · exact .inl (len ▸ a.minimal y q (by omega))

theorem Shortest.outside (a : Shortest p) (ij : i < j) (jl : j < p.length)
    (hi : G.Adj y (p.getVert i)) (hj : G.Adj y (p.getVert j)) :
    p.length ≤ p.length-j+i+2 ∨ (p.length-j+i+2)%2 = 0 := by
  let q : G.Walk y y := Walk.cons hj
    (((p.drop j).append (p.take i)).append (Walk.cons hi.symm Walk.nil))
  have len : q.length = p.length-j+i+2 := by
    simp only [q,Walk.length_cons,Walk.length_append,Walk.take_length,
      Walk.drop_length,Walk.length_nil]
    omega
  by_cases h : (p.length-j+i+2)%2 = 0
  · exact .inr h
  · exact .inl (len ▸ a.minimal y q (by omega))

theorem Shortest.gap (a : Shortest p) (il : i < p.length) (jl : j < p.length)
    (hi : G.Adj y (p.getVert i)) (hj : G.Adj y (p.getVert j)) :
    i = j ∨ i+2 = j ∨ j+2 = i ∨ i+p.length = j+2 ∨ j+p.length = i+2 := by
  have := a.parity
  rcases lt_trichotomy i j with lt|eq|gt
  · have := a.arc lt jl hi hj
    have := a.outside lt jl hi hj
    omega
  · exact .inl eq
  · have := a.arc gt il hj hi
    have := a.outside gt il hj hi
    omega

theorem Shortest.visits (a : Shortest p) (long : 5 ≤ p.length) (y : V) :
    ((range p.length).filter fun i => G.Adj y (p.getVert i)).card ≤ 2 := by
  by_contra! many
  obtain ⟨i,im,j,jm,k,km,ij,ik,jk⟩ := two_lt_card.mp many
  simp only [mem_filter,mem_range] at im jm km
  have := a.gap im.1 jm.1 im.2 jm.2
  have := a.gap im.1 km.1 im.2 km.2
  have := a.gap jm.1 km.1 jm.2 km.2
  have := a.parity
  omega

end Erdos917.Region
