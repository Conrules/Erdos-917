import Erdos917.FrameUniform

/-!
# The common labels agree with all four anchors
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q : V} {i j k l : Fin 4} {f : V → Fin 5} {g : Fin 4 → Fin 5}

omit [Fintype V] in
theorem FrameLabel.away (hx : FrameLabel G F v x i) :
    ∃ k l, k ≠ l ∧ i ≠ k ∧ i ≠ l ∧ FixedAt G F v x i k l := by
  rcases hx.maps with ⟨k,ik,h⟩|⟨j,a,b,ij,ja,ba,h⟩
  · obtain ⟨l,lk,li,_⟩ := other_center k i i
    exact ⟨k,l,lk.symm,ik,li.symm,h _ lk.symm⟩
  obtain ⟨k,ki,ka,kj⟩ := other_center i a j
  obtain ⟨l,li,la,lk⟩ := other_center i a k
  exact ⟨k,l,lk.symm,ki.symm,li.symm,h k l lk.symm ⟨.inl ⟨ka,la⟩,.inl ⟨ki,kj⟩⟩⟩

omit [Fintype V] in
theorem FrameLabel.avoids_anchor (hx : FrameLabel G F v x i)
    (r : FourFrame G F v) (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (all : ∀ a, Center F v a) : ¬G.Adj x (v i) := by
  obtain ⟨k,l,kl,ik,il,h⟩ := hx.away
  obtain ⟨f,g,m,rep⟩ := r.full_map crit pair le (all k) (all l) kl
  intro e
  exact m.proper x hx.out _ e ((h f g m).trans (rep.other i ik il))

def Framed (G F : SimpleGraph V) (v : Fin 4 → V) (x : V) (i : Fin 4) : Prop :=
  x = v i ∨ FrameLabel G F v x i

omit [Fintype V] in
theorem Framed.independent (hx : Framed G F v x i) (hy : Framed G F v y i)
    (r : FourFrame G F v) (crit : EdgeCritical G 5) (pair : Coupled G F) (le : F ≤ G)
    (all : ∀ a, Center F v a) : ¬G.Adj x y := by
  rcases hx with rfl|u <;> rcases hy with rfl|w
  · exact fun e => e.ne rfl
  · exact fun e => w.avoids_anchor r crit pair le all e.symm
  · exact u.avoids_anchor r crit pair le all
  exact u.independent w r crit pair le all

noncomputable def framePart (G F : SimpleGraph V) (v : Fin 4 → V) : Finset V :=
  univ.filter fun x => ∃ i, Framed G F v x i

theorem FourFrame.part_colorable (r : FourFrame G F v) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G) (all : ∀ a, Center F v a) :
    (G.induce (framePart G F v : Set V)).Colorable 4 := by
  have h (x : ↥(framePart G F v)) : ∃ i, Framed G F v x i := (mem_filter.mp x.property).2
  choose label proof using h
  refine ⟨Coloring.mk label ?_⟩
  intro x y e eq
  have same : Framed G F v y (label x) := by rw [eq]; exact proof y
  exact (proof x).independent same r crit pair le all e


end Erdos917
