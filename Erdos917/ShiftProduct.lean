import Erdos917.LinkedTriangle

/-!
# Restricting a pair of shores when the third anchor changes

A maximum independent set in a subset loses at most the cover
size of the full set. The cross-product bound needs no new
choice of a cover on the full set.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {A B I P Q : Finset V} {a b c : V}

theorem MaxStable.cover_subset {J : Finset V} (u : MaxStable G A I)
    (v : MaxStable G P J) (sub : P ⊆ A) : (P \ J).card ≤ (A \ I).card := by
  have bound := v.best (P ∩ I) inter_subset_left (fun x hx y hy =>
    u.ind x (mem_inter.mp hx).2 y (mem_inter.mp hy).2)
  have rem : P \ I ⊆ A \ I := by
    intro x hx
    exact mem_sdiff.mpr ⟨sub (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have count := card_sdiff_add_card_inter P I
  have cnt := card_sdiff_add_card_eq_card v.sub
  have lim := card_le_card rem
  omega

variable [Fintype V]

theorem shifted_cover_product (h : Anchors F a b c P Q) (crit : EdgeCritical G 5)
    (le : F ≤ G) (nar : Narrow G F) (ma : ∀ z ∈ P, ¬F.Adj a z)
    (mb : ∀ z ∈ Q, ¬F.Adj b z) (v : MaxStable G P I) (sub : Q ⊆ B)
    {i j q : ℕ} (s : ShoreData G F b B i j q) :
    ∃ X Y : ℝ, 0 ≤ X ∧ 0 ≤ Y ∧
      2*(P.card : ℝ)-cost F 4 a-(P \ I).card ≤ X ∧
      2*(Q.card : ℝ)-cost F 4 b-i ≤ Y ∧ X*Y ≤ holes F P Q := by
  obtain ⟨J,w⟩ := maxStable_exists G Q
  let x := (P \ I).card + (2*I.card-lack F a)
  have first : 2*(P.card : ℝ)-cost F 4 a-(P \ I).card ≤ (x : ℝ) := by
    have cnt := card_sdiff_add_card_eq_card v.sub
    have l : 2*P.card ≤ x+lack F a+4+(P \ I).card := by unfold x; omega
    have l' : 2*(P.card : ℝ) ≤ (x : ℝ)+lack F a+4+(P \ I).card := by exact_mod_cast l
    unfold cost
    linarith only [l']
  by_cases big : 3 ≤ Q.card
  · have large := big.trans (card_le_card sub)
    obtain ⟨K,r,sz⟩ := s.exactCover large
    have lim := r.cover_subset w sub
    have cnt := card_sdiff_add_card_eq_card w.sub
    let y := (Q \ J).card + (2*J.card-lack F b)
    refine ⟨x,y,Nat.cast_nonneg _,Nat.cast_nonneg _,first,?_,?_⟩
    · have l : 2*Q.card ≤ y+lack F b+4+i := by unfold y; omega
      have l' : 2*(Q.card : ℝ) ≤ (y : ℝ)+lack F b+4+i := by exact_mod_cast l
      unfold cost
      linarith only [l']
    have prod : x*y ≤ holes F P Q := (h.cover_product crit le nar ma mb v w big).trans
      (holes_mono le (Subset.refl _) (Subset.refl _))
    exact_mod_cast prod
  refine ⟨x,0,Nat.cast_nonneg _,le_rfl,first,?_,by rw [mul_zero]; exact Nat.cast_nonneg _⟩
  have few : (Q.card : ℝ) ≤ 2 := by exact_mod_cast (show Q.card ≤ 2 by omega)
  unfold cost
  linarith only [few,Nat.cast_nonneg (α := ℝ) (lack F b),Nat.cast_nonneg (α := ℝ) i]

end Erdos917