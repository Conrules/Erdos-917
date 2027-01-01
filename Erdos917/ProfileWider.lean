import Erdos917.ProfileManyTests

/-!
# Separating the color error from the number of failed tests
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L T : Finset V} {u v x y z p b : V}
  {r k d i j ℓ t h n : ℕ} {q β : ℝ} {w : ℕ → V} {f : V → Fin 5}

theorem enlarge_error (m : Dye G x y r f) (le : r ≤ d) : Dye G x y d f :=
  ⟨m.proper,m.first,m.last,
    ⟨m.left.size,m.left.avoid,fun S => (m.left.rare S).trans le⟩,
    ⟨m.right.size,m.right.avoid,fun S => (m.right.rare S).trans le⟩⟩

/-- Use a book with a stricter error bound before taking the union of
failures over a longer fixed list. -/
theorem Parts.wider [Fintype V] {h n : ℕ} {F : V → V → V → Fin 5} (p : Parts G A B C O q β r) (crit : EdgeCritical G 5)
    (bound : 5*k+1 ≤ r) (book : Book G r F) (keep : Stable G R r h F)
    (le : r ≤ d) (cost : 2*(exceptions G G.Adj k).card+n*h ≤ d*d) :
    WideReady G A (B ∪ C) R d n := by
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
  exact h.2 ⟨_,enlarge_error col le,fun z hz => by_contradiction fun u => no ⟨z,hz,col,u⟩⟩


theorem PathScale.wider_errors {η : ℝ} (a : PathScale η n k t) (room : η*n ≤ r)
    (ex : (d:ℝ) ≤ η^4/1024*n^2) (num : (ℓ:ℝ)*η ≤ 1) :
    2*d+ℓ*t ≤ r*r := by
  have pos := a.pos
  have nn := a.num_pos
  have one := a.small
  have el := mul_le_mul_of_nonneg_right num (show 0 ≤ η^2*(n:ℝ)^2 by positivity)
  have de := mul_le_mul_of_nonneg_right (pow_le_one₀ pos.le one (n := 2))
    (show 0 ≤ η^2*(n:ℝ)^2 by positivity)
  have sl := mul_le_mul_of_nonneg_left a.su (Nat.cast_nonneg (α := ℝ) ℓ)
  have hi : 2*(d:ℝ)+ℓ*t ≤ (r:ℝ)*r := by
    linarith only [ex,el,de,sl,pow_le_pow_left₀ (by positivity) room 2,
      show 0 ≤ η^2*(n:ℝ)^2 by positivity]
  exact_mod_cast hi

end Erdos917.Profile
