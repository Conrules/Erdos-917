import Erdos917.BudgetOddBound

/-!
# A bound on common neighbors of an odd subgraph and one extra vertex
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}
    {K L R X Y C : Finset V} {n k t : ℕ}
    {z : V} {w : V → Fin 5} {O : Set V}

theorem JointOdd.cost [Fintype V] (h : JointOdd G a y C) (crit : EdgeCritical G 5)
    (size : 3 ≤ C.card) : 2*C.card+1 ≤ lack G a := by
  choose p no edge one using fun u : C => h.private_contact crit u.property
  have inj : Function.Injective p := by
    intro u v eq
    apply Subtype.ext
    exact one v u.val u.property (eq ▸ edge u)
  let T := univ.image p
  have dis : Disjoint C T := by
    apply Finset.disjoint_left.mpr
    intro z hz m
    obtain ⟨u,_,rfl⟩ := mem_image.mp m
    exact h.stable crit size u.property hz (edge u)
  have away : a ∉ C ∪ T := by
    intro m
    rcases mem_union.mp m with na|nt
    · exact h.out na
    obtain ⟨u,_,eq⟩ := mem_image.mp nt
    have hit := edge u
    rw [eq] at hit
    exact h.miss _ u.property hit.symm
  have sub : insert a (C ∪ T) ⊆ univ.filter (fun z => ¬G.Adj a z) := by
    intro z m
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp m with rfl|m
    · exact fun e => e.ne rfl
    rcases mem_union.mp m with n|t
    · exact h.miss _ n
    obtain ⟨u,_,rfl⟩ := mem_image.mp t
    exact no u
  have cap := card_le_card sub
  have eq : T.card = C.card := by
    unfold T
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]
  rw [card_insert_of_notMem away,card_union_of_disjoint dis,eq,← two_mul] at cap
  exact cap

end Erdos917.Budget
