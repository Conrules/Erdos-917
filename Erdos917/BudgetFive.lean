import Erdos917.BudgetBundles

/-!
# A five-cycle supplied by two contacts of a common vertex
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}
    {D Y : Finset V}
    {H : SimpleGraph V} {L R : V → V} {z : V}
    {J : V → Finset V} {w : V → Fin 5}
    {u v t : V}

/-- For y, the two chosen vertices are L y and R y. The five edges
follow b, c, L y, y, R y, b. Only the displayed spokes must be retained. -/
structure Shared (G F : SimpleGraph V) (a b c : V) (A D : Finset V) (L R : V → V) :
    Prop where
  triangle : Anchors F a b c A (↑(∅ : Finset V) : Set V)
  miss : ∀ x ∈ A, ¬G.Adj a x
  away : ∀ y ∈ D, y ≠ b ∧ y ≠ c
  center : ∀ y ∈ D, G.Adj a y
  left : ∀ y ∈ D, G.Adj a (L y) ∧ G.Adj c (L y) ∧ G.Adj y (L y)
  right : ∀ y ∈ D, G.Adj a (R y) ∧ F.Adj b (R y) ∧ G.Adj y (R y)
  left_ne : ∀ y ∈ D, L y ≠ b
  off : ∀ y ∈ D, L y ∉ D ∧ R y ∉ D

noncomputable def cycle (b c : V) (L R : V → V) (y : V) : Finset V :=
  {b,c,L y,y,R y}

theorem odd_cycle (bc : G.Adj b c) (cu : G.Adj c u) (yu : G.Adj y u)
    (yv : G.Adj y v) (bv : G.Adj b v) :
    ¬ TwoOn G (↑({b,c,u,y,v} : Finset V) : Set V) := by
  rintro ⟨w,P,small,inside,proper⟩
  have mb : b ∈ ({b,c,u,y,v} : Finset V) := by simp
  have mc : c ∈ ({b,c,u,y,v} : Finset V) := by simp
  have mu : u ∈ ({b,c,u,y,v} : Finset V) := by simp
  have my : y ∈ ({b,c,u,y,v} : Finset V) := by simp
  have mv : v ∈ ({b,c,u,y,v} : Finset V) := by simp
  have eq := same_alternative small (inside c mc) (inside b mb) (inside u mu)
    (proper _ mc _ mb bc.symm) (proper _ mc _ mu cu)
  have eq' := same_alternative small (inside y my) (inside u mu) (inside v mv)
    (proper _ my _ mu yu) (proper _ my _ mv yv)
  exact proper _ mb _ mv bv (eq.trans eq')

theorem Shared.groups (h : Shared G F a b c A D L R) (le : F ≤ G) :
    Groups G a b c A D (cycle b c L R) := by
  refine ⟨Anchors.subsets (A := A) (B := ∅) h.triangle le
    (Subset.refl A) (Subset.refl ∅),h.miss,h.center,h.away,?_,?_,?_⟩
  · intro y m z hz
    simp only [cycle,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    · exact le h.triangle.ab
    · exact le h.triangle.ac
    · exact (h.left y m).1
    · exact h.center _ m
    · exact (h.right y m).1
  · intro y m z hz zd
    simp only [cycle,mem_insert,mem_singleton] at hz
    rcases hz with e|e|e|e|e
    · exact ((h.away z zd).1 e).elim
    · exact ((h.away z zd).2 e).elim
    · exact ((h.off y m).1 (e ▸ zd)).elim
    · exact e
    · exact ((h.off y m).2 (e ▸ zd)).elim
  · intro y m
    exact odd_cycle (le h.triangle.bc) (h.left _ m).2.1 (h.left _ m).2.2
      (h.right _ m).2.2 (le (h.right _ m).2.1)

end Erdos917.Budget
