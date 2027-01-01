import Erdos917.ProfileProbe

/-!
# Simultaneous color tests for any prescribed number of vertices
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L T : Finset V} {u v x y z p b : V}
  {r k d i j ℓ : ℕ} {q β : ℝ} {w : ℕ → V} {f : V → Fin 5}

/-- A uniform allowance for each set of at most k fixed vertices. -/
def WideReady (G : SimpleGraph V) (A T R : Finset V) (r k : ℕ) : Prop :=
  ∀ L ⊆ R, L.card ≤ k →
    tally (A ×ˢ T) (fun e => Fails G r L e.1 e.2) ≤ r*r

theorem WideReady.restrict (ok : WideReady G A T R r k) (sub : W ⊆ T) :
    WideReady G A W R r k := by
  intro L h size
  exact le_trans (tally_mono (product_subset_product (Subset.refl _) sub) (fun _ _ u => u))
    (ok L h size)

theorem WideReady.four (ok : WideReady G A T R r k) (lo : 4 ≤ k) :
    Ready G A T R r (r*r) :=
  fun L h size => ok L h (size.trans lo)

theorem WideReady.many_columns (ok : WideReady G A B R r k)
    (s : Parts G A B C O q β r) (sub : L ⊆ R) (size : L.card ≤ k)
    (ax : U ⊆ A) (big : r < U.card) (by' : W ⊆ B) (mass : A.card*q < (W.card:ℝ)) :
    ∃ x ∈ U, ∃ y ∈ W, G.Adj x y ∧ Pass G r L x y := by
  have upper := ok L sub size
  have rows : (∑ x ∈ A, tally B (Fails G r L x)) ≤ r*r := by
    simp only [tally,card_filter,sum_product] at upper ⊢
    exact upper
  obtain ⟨x,hx,low⟩ : ∃ x ∈ U, tally B (Fails G r L x) ≤ r := by
    by_contra! high
    have ev : U.card * (r+1) ≤ r*r := by
      apply le_trans _ ((sum_le_sum_of_subset (f := fun x => tally B (Fails G r L x)) ax).trans rows)
      simpa using (sum_le_sum (s := U) (fun x h => show r+1 ≤ tally B (Fails G r L x)
        from high x h))
    have small : (r+1)*(r+1) ≤ r*r := (Nat.mul_le_mul_right (r+1) big).trans ev
    nlinarith only [small]
  have few := (tally_mono (p := Fails G r L x) (q := Fails G r L x)
    (show W ∩ hits G B x ⊆ B from inter_subset_left.trans by') (fun _ _ u => u)).trans low
  obtain ⟨y,hy,succeed⟩ := Region.select (few.trans_lt (s.hit_many (ax hx) by' mass))
  obtain ⟨yw,yh⟩ := mem_inter.mp hy
  have xy := (hits_iff.mp yh).2.symm
  exact ⟨x,hx,y,yw,xy,by_contradiction fun e => succeed ⟨xy,e⟩⟩

theorem Parts.wide_ready [Fintype V] {h n : ℕ} {F : V → V → V → Fin 5} (p : Parts G A B C O q β r) (crit : EdgeCritical G 5)
    (bound : 5*k+1 ≤ r) (book : Book G r F) (keep : Stable G R r h F)
    (cost : 2*(exceptions G G.Adj k).card+n*h ≤ r*r) :
    WideReady G A (B ∪ C) R r n := by
  intro L sub size
  apply le_trans _ cost
  let bad := fun e : V × V => Exceptional G G.Adj k e.1 e.2
  let T := A ×ˢ (B ∪ C)
  let D := (exceptions G G.Adj k).card
  have first : tally T bad ≤ D := by
    apply card_le_card
    exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  have second : tally T (fun e => bad e.swap) ≤ D := by
    apply card_le_card_of_injOn Prod.swap
    · exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    · exact Prod.swap_injective.injOn
  have both := (tally_or T bad (fun e => bad e.swap)).trans (Nat.add_le_add first second)
  rw [← two_mul] at both
  have lost : tally T (fun e => ∃ z ∈ L, lostTest G r F z e) ≤ n*h := by
    apply le_trans _ (Nat.mul_le_mul_right h size)
    apply tally_any (R := lostTest G r F) (fun _ _ h => h)
    intro z hz
    apply le_trans _ (keep z (sub hz))
    exact tally_mono (subset_univ _) (fun _ _ u => u)
  apply le_trans _ (Nat.add_le_add both lost)
  apply tally_cover
  intro e he h
  obtain ⟨xa,y⟩ := mem_product.mp he
  by_cases fail : bad e ∨ bad e.swap
  · exact .inl fail
  have ok : ¬Exceptional G G.Adj k e.1 e.2 := fun c => fail (.inl c)
  have rev : ¬Exceptional G G.Adj k e.2 e.1 := fun c => fail (.inr c)
  have col : Dye G e.1 e.2 r (F e.1 e.2) := by
    apply book
    rcases mem_union.mp y with yb|yc
    · exact p.has_dye crit bound xa yb h.1 ok rev
    · exact p.flip.has_dye crit bound xa yc h.1 ok rev
  right
  by_contra no
  exact h.2 ⟨_,col,fun z hz => by_contradiction fun u => no ⟨z,hz,col,u⟩⟩

end Erdos917.Profile
