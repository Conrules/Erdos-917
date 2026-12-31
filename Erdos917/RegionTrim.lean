import Erdos917.RegionBook

/-!
# Controlling failed tests simultaneously in the two orders of a pair
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}
  {F : V → V → V → Fin 5} {R : V → V → Prop} {n e μ : ℕ}

def Related (G : SimpleGraph V) (S : Finset V) (r b : ℕ)
    (F : V → V → V → Fin 5) (x z : V) : Prop :=
  tally S (Miss G r F x z) ≤ b ∧ tally S (Miss G r F z x) ≤ b

noncomputable def goodRows (S : Finset V) (L : V → V → Prop) (b : ℕ) :=
  S.filter fun x => tally S (fun z => ¬L x z) ≤ b

theorem mem_goodRows : x ∈ goodRows S L b ↔ x ∈ S ∧ tally S (fun z => ¬L x z) ≤ b :=
  mem_filter

theorem goodRows_sub (S : Finset V) (L : V → V → Prop) (b : ℕ) : goodRows S L b ⊆ S :=
  filter_subset _ _

theorem related_cost (G : SimpleGraph V) (S : Finset V) (r b : ℕ)
    (F : V → V → V → Fin 5) :
    pairs S (fun x z => ¬Related G S r b F x z)*b ≤ 2*volume G S r F := by
  let R (x z : V) := b < tally S (Miss G r F x z)
  have split : pairs S (fun x z => ¬Related G S r b F x z) ≤
      pairs S R + pairs S (fun x z => R z x) := by
    apply pairs_cover
    intro x _ z _ no
    unfold Related at no
    unfold R
    omega
  rw [← pairs_flip S R] at split
  have le : pairs S R*b ≤ volume G S r F := by
    rw [pairs_sum,sum_mul]
    exact sum_le_sum fun x _ => tally_mark S (fun z => tally S (Miss G r F x z)) b
  apply (Nat.mul_le_mul_right _ split).trans
  rw [Nat.add_mul,two_mul]
  exact Nat.add_le_add le le

theorem row_cost (S : Finset V) (L : V → V → Prop) (b : ℕ) :
    (S.card - (goodRows S L b).card)*b ≤ pairs S (fun x z => ¬L x z) := by
  let g (x : V) := tally S (fun z => ¬ L x z)
  have eq : tally S (fun x => ¬b < g x) = (goodRows S L b).card := by
    unfold tally goodRows
    congr 1
    ext x
    simp [g]
  have := tally_split S (fun x => b < g x)
  rw [pairs_sum]
  apply le_trans _ (tally_mark S g b)
  exact Nat.mul_le_mul_right _ (by omega)

theorem related_loss (pos : 0 < b) (small : 2*volume G S r F ≤ b*b*b) :
    S.card ≤ (goodRows S (Related G S r b F) b).card + b := by
  have l := (Nat.mul_le_mul_right b (row_cost S (Related G S r b F) b)).trans
    ((related_cost G S r b F).trans small)
  have a := Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right l pos) pos
  omega

theorem related_self (z : V) (p : Related G S r b F x z) : Related G S r b F x x := by
  have small : tally S (Miss G r F x x) ≤ b := by
    apply le_trans _ p.1
    apply tally_mono (Subset.refl _)
    intro y _ err
    exact ⟨err.1,fun a => err.2 ⟨a.1,fun ne => (ne rfl).elim⟩⟩
  exact ⟨small,small⟩

theorem related_access (su : U ⊆ S) (self : Related G S r b F x x)
    (ok : ∀ z ∈ W, Related G S r b F x z) :
    tally U (fun t => ¬Works G x t r W) ≤ (W.card+1)*b := by
  apply le_trans _ (Nat.mul_le_mul_right b (card_insert_le x W))
  apply tally_any (R := Miss G r F x)
  · intro t _ no
    by_contra! good
    apply no
    intro e
    have base := good x (mem_insert_self x W)
    have yes : Dye G x t r (F x t) := by
      by_contra bad
      exact base ⟨e,fun a => bad a.1⟩
    refine ⟨F x t,yes,?_⟩
    intro z m
    by_contra miss
    exact good z (mem_insert_of_mem m) ⟨e,fun a => miss a.2⟩
  · intro z m
    have a : Related G S r b F x z := by
      rcases mem_insert.mp m with eq|wm
      · exact eq.symm ▸ self
      · exact ok z wm
    exact (tally_mono su (fun _ _ h => h)).trans a.1

end Erdos917.Region
