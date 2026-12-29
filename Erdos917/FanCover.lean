import Erdos917.ShiftProduct
import Erdos917.TriangleCounts

/-!
# Two rank contributions measured against the same set of columns
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {P Q B I : Finset V}
    {a b c : V}

theorem rank_cover_floor (h : Anchors F a b c P Q) (crit : EdgeCritical G 5)
    (le : F ≤ G) (nar : Narrow G F) (ma : ∀ z ∈ P, ¬F.Adj a z)
    (mb : ∀ z ∈ Q, ¬F.Adj b z) (v : MaxStable G P I) (sub : Q ⊆ B)
    {i j q : ℕ} (s : ShoreData G F b B i j q) :
    ∃ X Y : ℝ, ((P \ I).card:ℝ) ≤ X ∧ 0 ≤ Y ∧
      2*(P.card : ℝ)-cost F 4 a-(P \ I).card ≤ X ∧
      2*(Q.card : ℝ)-cost F 4 b-i ≤ Y ∧ X*Y ≤ holes F P Q := by
  obtain ⟨J,w⟩ := maxStable_exists G Q
  let x := (P \ I).card + (2*I.card-lack F a)
  have reserve : ((P \ I).card:ℝ) ≤ x := Nat.cast_le.mpr (Nat.le_add_right _ _)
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
    refine ⟨x,y,reserve,Nat.cast_nonneg _,first,?_,?_⟩
    · have l : 2*Q.card ≤ y+lack F b+4+i := by unfold y; omega
      have l' : 2*(Q.card : ℝ) ≤ (y : ℝ)+lack F b+4+i := by exact_mod_cast l
      unfold cost
      linarith only [l']
    have prod : x*y ≤ holes F P Q := (h.cover_product crit le nar ma mb v w big).trans
      (holes_mono le (Subset.refl _) (Subset.refl _))
    exact_mod_cast prod
  refine ⟨x,0,reserve,le_rfl,first,?_,by rw [mul_zero]; exact Nat.cast_nonneg _⟩
  have few : (Q.card : ℝ) ≤ 2 := by exact_mod_cast (show Q.card ≤ 2 by omega)
  unfold cost
  linarith only [few,Nat.cast_nonneg (α := ℝ) (lack F b),Nat.cast_nonneg (α := ℝ) i]

theorem rank_two_bounds (h : Anchors F a b c P Q) (crit : EdgeCritical G 5)
    (le : F ≤ G) (nar : Narrow G F) (ma : ∀ z ∈ P, ¬F.Adj a z)
    (mb : ∀ z ∈ Q, ¬F.Adj b z) (v : MaxStable G P I) (sub : Q ⊆ B)
    {i j q : ℕ} (s : ShoreData G F b B i j q) {Z : ℝ}
    (pos : 0 ≤ Z) (keep : Z ≤ max 0 (2*(Q.card:ℝ)-cost F 4 b-i)) :
    (2*(P.card:ℝ)-cost F 4 a-(P \ I).card)*Z ≤ (holes F P Q:ℝ) ∧
    (2*(P.card:ℝ)-cost F 4 a)*Z ≤ 2*(holes F P Q:ℝ) := by
  obtain ⟨X,Y,x,y,l,r,paid⟩ := rank_cover_floor h crit le nar ma mb v sub s
  have zz := keep.trans (max_le y r)
  have nx := (Nat.cast_nonneg _).trans x
  have one := (mul_le_mul_of_nonneg_left zz nx).trans paid
  refine ⟨(mul_le_mul_of_nonneg_right l pos).trans one,?_⟩
  linarith only [one,mul_le_mul_of_nonneg_right (show 2*(P.card:ℝ)-cost F 4 a ≤ 2*X from
    by linarith only [l,x]) pos]

end Erdos917