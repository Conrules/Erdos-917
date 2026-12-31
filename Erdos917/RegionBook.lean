import Erdos917.RegionPairs

/-!
# Choosing one deletion coloring per ordered edge and counting the failed tests
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}
  {F : V → V → V → Fin 5} {R : V → V → Prop} {n e μ : ℕ}

def Book (G : SimpleGraph V) (r : ℕ) (F : V → V → V → Fin 5) : Prop :=
  ∀ x y, (∃ f, Dye G x y r f) → Dye G x y r (F x y)

theorem choose_book (G : SimpleGraph V) (r : ℕ) : ∃ F, Book G r F := by
  have one (x y : V) : ∃ f, (∃ g, Dye G x y r g) → Dye G x y r f := by
    by_cases h : ∃ g, Dye G x y r g
    · obtain ⟨g,p⟩ := h
      exact ⟨g,fun _ => p⟩
    · exact ⟨fun _ => 0,fun a => (h a).elim⟩
  choose F h using one
  exact ⟨F,h⟩

def Miss (G : SimpleGraph V) (r : ℕ) (F : V → V → V → Fin 5) (x z y : V) : Prop :=
  G.Adj x y ∧ ¬(Dye G x y r (F x y) ∧ Test G x y (F x y) z)

noncomputable def volume (G : SimpleGraph V) (S : Finset V) (r : ℕ)
    (F : V → V → V → Fin 5) :=
  ∑ x ∈ S, ∑ z ∈ S, tally S (Miss G r F x z)

theorem Book.loss (h : Book G r F) (S : Finset V) (x y : V) :
    tally S (fun z => Miss G r F x z y) ≤
      2*r+(if Missing G r x y then S.card else 0) := by
  split
  · exact (tally_le _ _).trans (Nat.le_add_left _ _)
  · next ok =>
    rw [add_zero]
    by_cases ex : ∃ f, Dye G x y r f
    · have p := h x y ex
      apply le_trans _ (p.few S)
      exact tally_mono (Subset.refl _) fun _ _ miss t => miss.2 ⟨p,t⟩
    · have empty : tally S (fun z => Miss G r F x z y) = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_of_forall_notMem
        exact fun _ m => ok ⟨(mem_filter.mp m).2.1,ex⟩
      omega

theorem Book.total (h : Book G r F) (S : Finset V) :
    volume G S r F ≤ S.card*S.card*(2*r) + pairs S (Missing G r)*S.card := by
  let f (p : V × V) := tally S (fun z => Miss G r F p.1 z p.2)
  have eq : volume G S r F = ∑ p ∈ S ×ˢ S, f p := by
    rw [sum_product]
    apply sum_congr rfl
    intro x _
    exact tally_flip S S (Miss G r F x)
  rw [eq]
  have a := sum_le_sum (s := S ×ˢ S) (fun p _ => h.loss S p.1 p.2)
  rw [sum_add_distrib,sum_const,card_product,smul_eq_mul,← sum_filter,
    sum_const,smul_eq_mul] at a
  exact a

theorem Book.volume_bound [Fintype V] (h : Book G r F) (crit : EdgeCritical G 5)
    (depth : Deep G S d) (dp : 0 < d) (low : r ≤ d) (cut : 5*k+1 ≤ r)
    (size : S.card ≤ n) (dn : d ≤ n) :
    volume G S r F * (d*d) ≤
      3*n^4*r + 2*(exceptions G G.Adj k).card*n^3 := by
  have a := h.total S
  have b := depth.missing crit dp low cut
  have c := depth.twin_count low
  let e := (exceptions G G.Adj k).card
  let t := pairs S (Twin G r)
  change pairs S (Missing G r) ≤ t + 2*e at b
  change t * (d*d) ≤ S.card*S.card*S.card*r at c
  calc
    _ ≤ (n*n*(2*r)+(t+2*e)*n)*(d*d) := by
      apply Nat.mul_le_mul_right
      exact a.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul size size))
        (Nat.mul_le_mul b size))
    _ = (n*n*(2*r)+2*e*n)*(d*d) + (t*(d*d))*n := by ring
    _ ≤ (n*n*(2*r)+2*e*n)*(n*n) + (n*n*n*r)*n := by
      have upper : t*(d*d) ≤ n*n*n*r := c.trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul size size) size))
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul dn dn))
        (Nat.mul_le_mul_right _ upper)
    _ = _ := by unfold e; ring

end Erdos917.Region
