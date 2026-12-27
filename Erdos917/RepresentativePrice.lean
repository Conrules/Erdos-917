import Erdos917.RepresentativeSum
import Erdos917.PartPrice

/-!
# Charging representatives to exterior holes

One extra unit per representative is absorbed by the two units per
shore vertex already reserved in the exterior inequality.
-/

namespace Erdos917.Representative
open SimpleGraph Finset Accounts
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}
    {m i q k j r : ℕ}

theorem available_slack (s : ShoreData G F a (shore F a b c) m i q)
    (le : F ≤ G) :
    (holes F (shore F a b c) (exterior F a b c) : ℝ) + 2*(shore F a b c).card ≤
    (side F a b c m i q).available (losses G F a b c m q)
      (common3 F a b c).card (between F a b c) (between F c a b) := by
  have pay := s.reach_estimate le le_rfl
  simp only [Side.available,Side.demand,Side.targets,side,losses,between]
  rw [holes_reverse F (shore F c a b),shore_swap F a c b]
  linarith only [pay]

theorem price (s : ShoreData G F a (shore F a b c) m i q)
    (v : ShoreData G F b (shore F b a c) k j r)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (le : F ≤ G) :
    let h := ((shore F a b c).card : ℝ)-m
    let B := (j : ℝ)-k
    let N := (side F a b c m i q).available (losses G F a b c m q)
      (common3 F a b c).card (between F a b c) (between F c a b)
    B*(h*(h-m)-N) ≤ 2*h*between F a b c := by
  intro h B N
  have bound : (holes F (shore F a b c) (exterior F a b c) : ℝ) +
      2*(shore F a b c).card ≤ N := available_slack s le
  have m0 : m ≤ (shore F a b c).card := (Nat.le_add_left m q).trans s.size
  have h0 : 0 ≤ h := sub_nonneg.mpr (Nat.cast_le.mpr m0)
  have h1 : h ≤ (shore F a b c).card := sub_le_self _ (Nat.cast_nonneg _)
  have B0 : 0 ≤ B := sub_nonneg.mpr (Nat.cast_le.mpr v.cover)
  have M0 : 0 ≤ between F a b c := Nat.cast_nonneg _
  by_cases big : 3 ≤ (shore F a b c).card
  · obtain ⟨U,hu,cu⟩ := s.exactCover big
    obtain ⟨W,hw,_,rk⟩ := v.reports
    have an := (shore_anchors t.ab t.ac t.bc).subsets le hu.sub hw.sub
    have d := aggregate an crit le hu.sub
      (fun _ hy => ((mem_shore F).mp (hw.sub hy)).2.1) hu.ind hw.ind rk
    rw [cu] at d
    have mono := holes_mono (F := F) le_rfl hu.sub hw.sub
    have raw := d.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ mono) _)
    have cast : (U.card : ℝ)^2*((j : ℝ)-k) ≤
        2*U.card*between F a b c +
          (U.card*((m : ℝ)+1)+holes F (shore F a b c) (exterior F a b c))*((j : ℝ)-k) := by
      rw [← Nat.cast_sub v.cover]
      unfold between exterior
      exact_mod_cast raw
    have eq : (U.card : ℝ) = h := by
      have sum := card_sdiff_add_card_eq_card hu.sub
      rw [cu] at sum
      unfold h
      rw [← sum, Nat.cast_add]
      ring
    rw [eq] at cast
    have slack : (holes F (shore F a b c) (exterior F a b c) : ℝ) + h ≤ N :=
      by linarith only [bound,h1,h0]
    unfold B
    unfold B at B0
    linarith only [cast,mul_le_mul_of_nonneg_left slack B0]
  have small : ((shore F a b c).card : ℝ) ≤ 2 :=
    by exact_mod_cast Nat.le_of_lt_succ (not_le.mp big)
  have low : h*(h-m)-N ≤ 0 := by
    have two : h-m ≤ 2 := (sub_le_self _ (Nat.cast_nonneg _)).trans (h1.trans small)
    linarith only [mul_le_mul_of_nonneg_left two h0,h1,bound,
      Nat.cast_nonneg (α := ℝ) (holes F (shore F a b c) (exterior F a b c))]
  exact (mul_nonpos_of_nonneg_of_nonpos B0 low).trans (by positivity)

end Erdos917.Representative