import Erdos917.OutsidePins

/-!
# The rank bound for bridges whose two witnesses are exceptional
-/

namespace Erdos917.Avoiding
open Finset SimpleGraph EdgeRows Rooted
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {X Y B : Finset V} {v : V}

theorem missing_le {D E : Type*} [Fintype D] [Fintype E] (H : D → E → Prop) :
    missing H ≤ Fintype.card D * Fintype.card E := by
  rw [← Fintype.card_prod]
  unfold missing
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

def Both (G : SimpleGraph V) (X Y B : Finset V) (x y : V) : Prop :=
  ∃ p ∈ B, ∃ q ∈ B, Cert G X Y p q x y

noncomputable def internalTargets (G : SimpleGraph V) (X Y B : Finset V) :=
  (X ×ˢ Y).filter fun e => Both G X Y B e.1 e.2

/-- The same isolated representative is added to every set on both
sides. It never meets the target rectangle. -/
theorem both_count (vx : v ∉ X) (vy : v ∉ Y) (G : SimpleGraph V) (B : Finset V) :
    (internalTargets G X Y B).card ≤ 3*B.card*Fintype.card V := by
  let H (x y : V) := x ∈ X ∧ y ∈ Y ∧ G.Adj x y
  let P (p : B) : Set V := {x | x = v ∨ G.Adj p.val x}
  let rep (_ : B) := v
  have yes : ∀ p : B, rep p ∈ P p := fun _ => Or.inl rfl
  have cert (e : V × V) (he : e ∈ internalTargets G X Y B) :
      ∃ i j : B, rep i ≠ e.1 ∧ rep j ≠ e.2 ∧ Bridge (box H (P i) (P j)) e.1 e.2 := by
    obtain ⟨pair,p,pb,q,qb,b⟩ := mem_filter.mp he
    obtain ⟨hx,hy⟩ := mem_product.mp pair
    have off (x : V) (hx : x ∈ X) : v ≠ x := fun eq => vx (eq.symm ▸ hx)
    have out (y : V) (hy : y ∈ Y) : v ≠ y := fun eq => vy (eq.symm ▸ hy)
    obtain ⟨⟨_,px,_,qy,xy⟩,L,R,l,r,cut⟩ := b
    refine ⟨⟨p,pb⟩,⟨q,qb⟩,off _ hx,out _ hy,
      ⟨Or.inr px,Or.inr qy,hx,hy,xy⟩,L,R,l,r,?_⟩
    rintro x y ⟨xp,yq,xm,ym,adj⟩ ne
    have px' : G.Adj p x := Or.resolve_left xp (off _ xm).symm
    have qy' : G.Adj q y := Or.resolve_left yq (out _ ym).symm
    exact cut ⟨xm,px',ym,qy',adj⟩ ne
  have bound := bridgeCount H P P rep rep yes yes _ cert
  have a := missing_le (fun (x : V) (j : B) => H x (rep j))
  have b := missing_le (fun (i : B) (y : V) => H (rep i) y)
  have c := missing_le (fun (i j : B) => H (rep i) (rep j))
  rw [Fintype.card_coe] at a b c
  have d := Nat.mul_le_mul_left B.card (card_le_univ B)
  linarith only [bound,a,b,c,d]

end Erdos917.Avoiding
