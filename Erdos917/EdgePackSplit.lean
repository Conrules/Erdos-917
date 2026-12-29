import Erdos917.EdgePackGreedy

/-!
# Separating used matching edges from available witnesses
-/

namespace Erdos917.EdgePack
open SimpleGraph Finset
open scoped Classical

open Avoiding TraceFit Rooted EdgeRows Reuse

variable {V : Type*} {G : SimpleGraph V} {X Y : Finset V}
  {A : V → V → Prop} {Z : Finset (V × V)} {m k t : ℕ}


theorem Packed.symm {l : ℕ} (p : Packed G A m l Z) {x w : V} (h : (x,w) ∈ Z) :
    (w,x) ∈ Z := by
  induction p with
  | empty => simp at h
  | @add l S _ f g _ _ ih =>
    simp only [mem_union,mem_image,mem_univ,true_and,Prod.mk.injEq] at h ⊢
    rcases h with (old|⟨j,hj,hj'⟩)|⟨j,hj,hj'⟩
    · exact .inl (.inl (ih old))
    · exact .inr ⟨j,hj',hj⟩
    exact .inl (.inr ⟨j,hj',hj⟩)

/-- A permits one of the left witnesses at every target edge. -/
def Offers (G : SimpleGraph V) (X Y : Finset V) (A : V → V → Prop) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y → ∃ p q, A x p ∧ Cert G X Y p q x y

def unused (A : V → V → Prop) (Z : Finset (V × V)) (p x : V) : Prop :=
  ¬ free A Z x p

def paid (Z : Finset (V × V)) (p x : V) : Prop := (x,p) ∉ Z

theorem split {l : ℕ} (pack : Packed G A m l Z) (ok : Offers G X Y A) :
    Avoiding.count X Y G.Adj ≤
      Avoiding.count X Y (Remaining G X Y (unused A Z)) +
      Avoiding.count X Y (Remaining G X Y (paid Z)) := by
  unfold Avoiding.count
  simp only [← sum_add_distrib]
  refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
  by_cases xy : G.Adj x y
  · obtain ⟨p,q,a,b⟩ := ok x hx y hy xy
    have d : Remaining G X Y (unused A Z) x y ∨ Remaining G X Y (paid Z) x y := by
      by_cases used : (x,p) ∈ Z
      · exact .inr ⟨p,not_not.mpr used,q,b⟩
      exact .inl ⟨p,not_not.mpr ⟨a,used,fun h => used (pack.symm h)⟩,q,b⟩
    split_ifs <;> first | norm_num1 <;> done | tauto
  split_ifs <;> norm_num

theorem paid_cost [Fintype V] (G : SimpleGraph V) (X : Finset V) (Z : Finset (V × V)) :
    Reuse.cost X (missed G (paid Z)) ≤ Z.card := by
  let W := (X ×ˢ univ).filter fun e => e ∈ Z
  have sub : W ⊆ Z := fun _ h => (mem_filter.mp h).2
  apply le_trans _ (Nat.cast_le.mpr (card_le_card sub))
  unfold W
  rw [← sum_boole,sum_product]
  refine sum_le_sum fun x _ => ?_
  rw [sum_boole]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p h
  exact mem_filter.mpr ⟨mem_univ _,not_not.mp (mem_filter.mp h).2.2⟩

end Erdos917.EdgePack
