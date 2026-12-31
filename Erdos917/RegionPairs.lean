import Erdos917.RegionNormalize

/-!
# Ordered pairs to which normalization does not apply
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}
  {F : V → V → V → Fin 5} {R : V → V → Prop} {n e μ : ℕ}

noncomputable def pairs (S : Finset V) (R : V → V → Prop) :=
  tally (S ×ˢ S) fun p => R p.1 p.2

theorem pairs_sum (S : Finset V) (R : V → V → Prop) :
    pairs S R = ∑ x ∈ S, tally S (R x) :=
  tally_product S (fun p => R p.1 p.2)

theorem pairs_flip (S : Finset V) (R : V → V → Prop) :
    pairs S R = pairs S (fun u v => R v u) := by
  rw [pairs_sum,pairs_sum]
  exact tally_flip _ _ _

theorem pairs_cover {P Q : V → V → Prop}
    (h : ∀ x ∈ S, ∀ y ∈ S, R x y → P x y ∨ Q x y) :
    pairs S R ≤ pairs S P + pairs S Q := by
  unfold pairs
  apply tally_cover
  intro p pm
  exact h _ (mem_product.mp pm).1 _ (mem_product.mp pm).2

theorem Deep.twin_count (h : Deep G S d) (low : r ≤ d) :
    pairs S (Twin G r) * (d*d) ≤ S.card*S.card*S.card*r := by
  rw [pairs_sum,sum_mul]
  have le := sum_le_sum (s := S) fun x _ => h.twins low x
  rw [sum_const,smul_eq_mul] at le
  simpa only [mul_assoc] using le

theorem exceptional_pairs [Fintype V] (G : SimpleGraph V) (S : Finset V) (k : ℕ) :
    pairs S (Exceptional G G.Adj k) ≤ (exceptions G G.Adj k).card := by
  apply card_le_card
  intro p m
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩

def Missing (G : SimpleGraph V) (r : ℕ) (x y : V) : Prop :=
  G.Adj x y ∧ ¬∃ f, Dye G x y r f

theorem Deep.missing [Fintype V] (h : Deep G S d)
    (crit : EdgeCritical G 5) (dp : 0 < d) (low : r ≤ d) (cut : 5*k+1 ≤ r) :
    pairs S (Missing G r) ≤ pairs S (Twin G r) + 2*(exceptions G G.Adj k).card := by
  let E := Exceptional G G.Adj k
  let R := fun x y => E x y ∨ E y x
  have le : pairs S R ≤ pairs S E + pairs S (fun x y => E y x) :=
    pairs_cover fun _ _ _ _ a => a
  rw [← pairs_flip S E] at le
  have cap := exceptional_pairs G S k
  have both : pairs S R ≤ 2*(exceptions G G.Adj k).card :=
    le.trans (by rw [two_mul]; exact Nat.add_le_add cap cap)
  apply le_trans _ (Nat.add_le_add_left both (pairs S (Twin G r)))
  apply pairs_cover
  intro x xm y ym a
  by_contra no
  have twin : ¬Twin G r x y := fun b => no (.inl b)
  have f : ¬E x y := fun b => no (.inr (.inl b))
  have g : ¬E y x := fun b => no (.inr (.inr b))
  exact a.2 (h.normalize crit xm ym a.1 dp low cut f g twin)

end Erdos917.Region
