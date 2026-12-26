import Erdos917.Coupled

/-!
# Simultaneous suppression of the five exceptional sets

Start with the marked pairs, include all pinning exceptions and
the vertex cuts, remove the rows with too many marked pairs and
finally suppress all collisions. An edge is kept only if neither
orientation has been removed.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem coupled_from_budget (crit : EdgeCritical G 5) (B : Finset (V × V)) (k : ℕ) :
    let D := fun x y => G.Adj x y ∧ (x,y) ∉ B
    ∃ F : SimpleGraph V, F ≤ G ∧ Coupled G F ∧
      (arcs G).card ≤ (arcs F).card + 2 * (B.card + (exceptions G D k).card +
        Fintype.card V * (5*k+1) + (overmarked B k ×ˢ (univ : Finset V)).card +
        (collisions G k).card) := by
  intro D
  obtain ⟨C,size,cut⟩ := vertexCuts G k
  let P := univ.filter (fun e : V × V => e.2 ∈ C e.1)
  have ps : P.card ≤ Fintype.card V * (5*k+1) := by
    have raw := sum_le_sum (s := univ) fun x _ => size x
    rw [sum_const,card_univ,smul_eq_mul] at raw
    have cnt : P.card = ∑ x : V, (C x).card := by
      simp only [P,card_filter,Fintype.sum_prod_type]
      simp
    exact cnt.le.trans raw
  let E := exceptions G D k
  let W := overmarked B k ×ˢ (univ : Finset V)
  let T := collisions G k
  let R := B ∪ E ∪ P ∪ W ∪ T
  let F := suppress G R
  have fresh {x y : V} (e : F.Adj x y) :
      (x,y) ∉ B ∧ (x,y) ∉ E ∧ y ∉ C x ∧ x ∉ overmarked B k ∧ (x,y) ∉ T := by
    have no : (x,y) ∉ R := e.2.1
    simp only [R,P,W,mem_union,mem_product,mem_filter,mem_univ,true_and,and_true,not_or] at no
    tauto
  have clean : CleanRows G F B k := by
    refine ⟨suppress_le _ _,?_,fun _ _ e => (fresh e).1,fun _ _ e => (fresh e).2.2.2.1,
      fun _ _ e => (fresh e).2.1,?_⟩
    · intro x ht
      apply (cut x ht).mono
      intro u hu
      have edge : F.Adj x u := hu
      exact ⟨edge.1,(fresh edge).2.2.1⟩
    intro x y e col
    rcases earlier_total e.ne with xy | yx
    · exact (fresh e).2.2.2.2 (mem_filter.mpr ⟨mem_univ _,xy,col⟩)
    exact (fresh e.symm).2.2.2.2 (mem_filter.mpr ⟨mem_univ _,yx,col.flip⟩)
  have cost : R.card ≤ B.card + E.card + Fintype.card V * (5*k+1) + W.card + T.card := by
    have p := card_union_le B E
    have q := card_union_le (B ∪ E) P
    have r := card_union_le (B ∪ E ∪ P) W
    have s := card_union_le (B ∪ E ∪ P ∪ W) T
    unfold R
    omega
  exact ⟨F,clean.le,clean.coupled crit,
    (arcs_suppress G R).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 cost) _)⟩

end Erdos917
