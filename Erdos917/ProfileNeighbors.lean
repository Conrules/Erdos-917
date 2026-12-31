import Erdos917.ProfileDepth

/-!
# Degree bounds at the ends of a path of length three
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d : ℕ} {q θ β δ E : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}

theorem Parts.BC_degree (s : Parts G A B C O q β r) (yB : y ∈ B) :
    (A.card:ℝ)*q+r < (hits G C y).card := by
  rw [← near_hits]
  exact s.flip.lower ⟨y,yB⟩

theorem Parts.BA_degree (s : Parts G A B C O q β r) (yB : y ∈ B) :
    A.card*(1-β)+r < ((hits G A y).card:ℝ) := by
  rw [← near_hits]
  exact s.base_degree ⟨y,yB⟩

theorem Guard.excludes (g : Guard G A B C O R q β r d p a)
    (ym : y ∈ hits G B p) : hits G C y ⊆ C \ hits G C p := by
  intro z hz
  exact mem_sdiff.mpr ⟨hits_sub hz,fun h => g.no_pair ym h (hits_iff.mp hz).2.symm⟩

theorem Guard.missed (g : Guard G A B C O R q β r d p a)
    (ym : y ∈ hits G B p) : ((hits G C y).card:ℝ) + (hits G C p).card ≤ C.card := by
  rw [← le_sub_iff_add_le,← card_remove hits_sub]
  exact Nat.cast_le.mpr (card_le_card (g.excludes ym))

theorem Guard.above_A (g : Guard G A B C O R q β r d p a)
    (ym : y ∈ hits G B p) :
    A.card*(1-β)+r+(hits G C p).card < ((hits G A y).card:ℝ) := by
  have col : A.card*(1+q)+r < ((hits G A y).card:ℝ)+(hits G C y).card := by
    rw [← near_hits,← near_hits]
    exact g.parts.columns ⟨y,hits_sub ym⟩
  linarith only [col,g.missed ym,g.parts.other]

theorem Guard.below_C (g : Guard G A B C O R q β r d p a) :
    ((hits G C p).card:ℝ)+r < A.card*β := by
  obtain ⟨y,ym⟩ := card_pos.mp g.many_B
  linarith only [g.missed ym,g.parts.BC_degree (hits_sub ym),g.parts.other]

theorem Guard.above_B (g : Guard G A B C O R q β r d p a) :
    (A.card:ℝ)*q+r < (hits G B p).card := by
  have e : (C.card:ℝ) < ((hits G B p).card:ℝ)+(hits G C p).card := by exact_mod_cast g.other
  linarith only [e,g.below_C,g.parts.other]

theorem Guard.start_count (g : Guard G A B C O R q β r d p a) :
    r < (hits G B p ∩ hits G B a).card := by
  have row : A.card*(1+q)+r < ((hits G B a).card:ℝ)+(hits G C a).card := by
    rw [← near_hits,← near_hits]
    exact g.parts.rows ⟨a,g.row⟩
  have cmp : (r:ℝ) < (hits G B p ∩ hits G B a).card := by
    have h := meet_size (B := B) (U := hits G B p) (W := hits G B a) hits_sub hits_sub
    linarith only [g.above_B,h,row,g.parts.side,g.parts.other,hits_le G C a,
      Nat.cast_nonneg (α := ℝ) r]
  exact_mod_cast cmp

theorem Guard.common_three (g : Guard G A B C O R q β r d p a)
    (ym : y ∈ hits G B p) (zm : z ∈ hits G C p) (uB : u ∈ B) :
    r < ((hits G A y ∩ hits G A z) ∩ hits G A u).card := by
  have e : (C.card:ℝ) < ((hits G B p).card:ℝ)+(hits G C p).card := by exact_mod_cast g.other
  have h := meet_size (B := A) (U := hits G A y) (W := hits G A z) hits_sub hits_sub
  have j := meet_size (B := A) (U := hits G A y ∩ hits G A z)
    (W := hits G A u) (inter_subset_left.trans hits_sub) hits_sub
  have cmp : (r:ℝ) < ((hits G A y ∩ hits G A z) ∩ hits G A u).card := by
    linarith only [e,h,j,g.above_A ym,g.flip.above_A zm,g.parts.BA_degree uB,
      g.parts.other,mul_pos g.parts.pos g.parts.q0,Nat.cast_nonneg (α := ℝ) r]
  exact_mod_cast cmp

end Erdos917.Profile
