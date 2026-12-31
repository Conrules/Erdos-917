import Erdos917.RegionRich

/-!
# Bounding pairs of endpoints with equal principal color sets
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}

variable {P : Finset (Fin 5)}

def Twin (G : SimpleGraph V) (r : ℕ) (x y : V) : Prop :=
  G.Adj x y ∧ ∃ f P, ProperOff G x y f ∧ f y = f x ∧ Tints G x f r P ∧ Tints G y f r P

noncomputable def common3 (G : SimpleGraph V) (S : Finset V) (x u v : V) :=
  nbr G S x ∩ meet G S u v

theorem twin_charge (p : Tints G x f r P) (proper : ProperOff G x y f)
    (same : f y = f x) (up : f u ∈ P) (vp : f v ∈ P) (uv : G.Adj u v)
    (S : Finset V) : (common3 G S x u v).card ≤ r := by
  have u4 : f u ≠ f x := fun e => p.avoid (e ▸ up)
  have v4 : f v ≠ f x := fun e => p.avoid (e ▸ vp)
  have pair := pair_of_two up vp (different proper u v uv u4 same) p.size
  have cost := tint_loss p (U := S) (B := common3 G S x u v) inter_subset_left
  rw [tally_filter,filter_true_of_mem] at cost
  · exact cost
  · intro z zm
    obtain ⟨_,zu,zv⟩ := mem_meet.mp (mem_inter.mp zm).2
    have ne := (different proper _ _ zu.symm u4 same).symm
    have ne' := (different proper _ _ zv.symm v4 same).symm
    rw [pair]
    simp [ne,ne']

def Pays (G : SimpleGraph V) (S : Finset V) (r : ℕ) (x y : V) (p : V × V) : Prop :=
  y ∈ common3 G S x p.1 p.2 ∧ (common3 G S x p.1 p.2).card ≤ r

theorem tally_product (S : Finset V) (R : V × V → Prop) :
    tally (S ×ˢ S) R = ∑ u ∈ S, tally S (fun v => R (u,v)) := by
  simp only [tally,card_filter,sum_product]

theorem Deep.pays (h : Deep G S d) (ym : y ∈ S) (low : r ≤ d)
    (p : Twin G r x y) : d*d ≤ tally (S ×ˢ S) (Pays G S r x y) := by
  obtain ⟨xy,f,P,e,same,t,a⟩ := p
  let B := Region.paint G S y f P
  have sub : B ⊆ S := paint_sub _ _ _ _ _
  rw [tally_product]
  calc
    _ ≤ B.card*d := Nat.mul_le_mul_right d (h.paint a ym low)
    _ = ∑ _ ∈ B, d := by simp
    _ ≤ ∑ u ∈ B, tally S (fun v => Pays G S r x y (u,v)) := by
      apply sum_le_sum
      intro u um
      apply (h.paint_degree a ym low (sub um)).trans
      apply card_le_card
      intro v vm
      obtain ⟨vb,vu⟩ := mem_nbr.mp vm
      have a1 := mem_paint.mp um
      have a2 := mem_paint.mp vb
      have mem : y ∈ common3 G S x u v := mem_inter.mpr
        ⟨mem_nbr.mpr ⟨ym,xy.symm⟩,mem_meet.mpr ⟨ym,a1.1.2.symm,a2.1.2.symm⟩⟩
      exact mem_filter.mpr ⟨sub vb,mem,twin_charge t e same a1.2 a2.2 vu.symm S⟩
    _ ≤ _ := sum_le_sum_of_subset sub

theorem Deep.twins (h : Deep G S d) (low : r ≤ d) (x : V) :
    tally S (Twin G r x) * (d*d) ≤ S.card*S.card*r := by
  let F := S.filter (Twin G r x)
  have many (y : V) (m : y ∈ F) : d*d ≤ tally (S ×ˢ S) (Pays G S r x y) :=
    h.pays (mem_filter.mp m).1 low (mem_filter.mp m).2
  have few (p : V × V) (_ : p ∈ S ×ˢ S) :
      tally F (fun y => Pays G S r x y p) ≤ r := by
    by_cases small : (common3 G S x p.1 p.2).card ≤ r
    · apply le_trans _ small
      apply card_le_card
      exact fun _ m => (mem_filter.mp m).2.1
    · have zero : tally F (fun y => Pays G S r x y p) = 0 :=
        card_eq_zero.mpr (eq_empty_of_forall_notMem fun _ m => small (mem_filter.mp m).2.2)
      omega
  have bound := tally_pile many few
  rw [card_product] at bound
  exact bound

end Erdos917.Region
