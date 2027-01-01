import Erdos917.ProfileSpineTotals
import Erdos917.ProfileSpineStart
import Erdos917.ProfilePopular

/-!
# Bounding the sum of two degrees using a contact in the third part
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L T : Finset V} {u v x y z p b : V}
  {r k d i j ℓ t h n : ℕ} {q β : ℝ} {w : ℕ → V} {f : V → Fin 5}

/-- The wide tests operate at error r. The degree hypotheses retain
an additional margin t to pay for the choice of the last vertex. -/
structure SpineTests (G : SimpleGraph V) (A B C O R : Finset V)
    (q β : ℝ) (r d k t h : ℕ) : Prop where
  probe : Probe G A B C O R q β r d
  strong : Parts G A B C O q β (r+t)
  small : vacancies G B C ≤ (A.card:ℝ)^2*q
  ready : WideReady G A (B ∪ C) R r (k+3)
  budget : 2*((B ∪ C).card:ℝ) ≤ k*(A.card*q)
  scale : 1 ≤ h
  width : 2*(B ∪ C).card ≤ h*t
  margin : r ≤ t
  cost : ((B ∪ C).card:ℝ)*↑(2*r*h^k) ≤ (A.card*q)^2

theorem SpineTests.swap (s : SpineTests G A B C O R q β r d k t h) :
    SpineTests G A C B O R q (1-β) r d k t h := by
  refine ⟨s.probe.swap,s.strong.flip,?_,?_,?_,s.scale,?_,s.margin,?_⟩
  · rw [vacancies_swap]
    exact s.small
  · rw [union_comm]
    exact s.ready
  · rw [union_comm]
    exact s.budget
  · rw [union_comm]
    exact s.width
  · rw [union_comm]
    exact s.cost

theorem SpineTests.high_cap (s : SpineTests G A B C O R q β r d k t h)
    (pr : p ∈ R) (ym : y ∈ hits G B p)
    (high : A.card*(1-β) ≤ ((hits G A p).card:ℝ))
    (mass : A.card*q < ((hits G C p).card:ℝ)) :
    ((hits G A p).card:ℝ)+(hits G C p).card < A.card := by
  let W := hits G C p
  have wc : W ⊆ C := hits_sub
  have bT := card_le_card (show B ⊆ B ∪ C from subset_union_left)
  have cost : (B.card:ℝ)*↑(2*r*h^k) ≤ (A.card*q)^2 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bT) (Nat.cast_nonneg _)).trans s.cost
  obtain ⟨ℓ,len,b,w,a,e⟩ := s.probe.parts.start_spine s.small s.budget s.scale cost
    (hits_sub ym) wc mass
  have cap : ℓ+3 ≤ k+3 := by omega
  have sz : (fixedList w ℓ p).card ≤ k+3 :=
    (fixedList_size w ℓ p).trans (by omega)
  have width := (Nat.mul_le_mul_left 2 bT).trans s.width
  obtain ⟨z,zm,few,lost⟩ := e.choose s.ready (a.list_sub s.probe pr) sz wc s.scale width s.margin
  obtain ⟨zw,zb⟩ := hits_iff.mp zm
  obtain ⟨zc,zp⟩ := hits_iff.mp zw
  have yp := (hits_iff.mp ym).2
  have lower := a.degree_lower s.strong zc
  rw [Nat.cast_add] at lower
  have rows := a.A_sum s.probe s.ready pr yp zp zb zc high cap lost
  have narrow : W.card ≤ h*t :=
    (card_le_card (wc.trans (show C ⊆ B ∪ C from subset_union_right))).trans
      (by have := s.width; omega)
  have cols := a.T_sum e s.probe.parts wc narrow few
  have two : (2:ℝ) ≤ ℓ := by exact_mod_cast a.at_least_two s.probe pr yp zw zb high
  have weight := mul_le_mul_of_nonneg_right two (mul_pos s.strong.pos s.strong.q0).le
  change ((hits G A p).card:ℝ) + W.card < A.card
  linarith only [lower,rows,cols,weight]

/-- Even a single neighbor in B suffices. Neither neighborhood on
the left side needs a separate positive lower bound. -/
theorem SpineTests.contact_cap (s : SpineTests G A B C O R q β r d k t h)
    (pr : p ∈ R) (ym : y ∈ hits G B p) :
    ((hits G A p).card:ℝ)+(hits G C p).card ≤ (A.card:ℝ)+r := by
  rcases (hits G C p).eq_empty_or_nonempty with empty|non
  · rw [empty,card_empty,Nat.cast_zero,add_zero]
    exact (hits_le G A p).trans (le_add_of_nonneg_right (Nat.cast_nonneg r))
  rcases lt_or_ge (A.card*q) ((hits G C p).card:ℝ) with mass|few
  · by_cases high : A.card*(1-β) ≤ ((hits G A p).card:ℝ)
    · exact (s.high_cap pr ym high mass).le.trans
        (le_add_of_nonneg_right (Nat.cast_nonneg r))
    apply s.probe.other_cap pr ym
    have m : ((hits G A p ∩ hits G A y).card:ℝ) ≤ (hits G A p).card := Nat.cast_le.mpr (card_le_card
      (show hits G A p ∩ hits G A y ⊆ hits G A p from inter_subset_left))
    exact m.trans (le_of_not_ge high)
  have enough : 2*((B ∪ C).card:ℝ) ≤ (↑(k+3:ℕ):ℝ)*(A.card*q) :=
    s.budget.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega))
      (mul_pos s.strong.pos s.strong.q0).le)
  have cap := s.probe.two_contacts s.ready enough s.small pr ⟨y,ym⟩ non
  linarith only [cap,few,Nat.cast_nonneg (α := ℝ) r]

end Erdos917.Profile
