import Erdos917.ProfileColumnCost

/-!
# Choosing and paying for a separate set at each column
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d α μ : ℕ} {q θ β δ E τ η : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}
  {Ω : ℝ} {κ ν : ℕ}
  {D H X₁ Y₁ : Finset V} {i j : Fin 5} {M m l t g : ℝ}
  {T : Finset (V × V)} {K : Finset V} {ω : V × V → ℝ} {ϕ : V → ℝ}
  {Z : V → Finset V} {L₀ : V → Prop}

def ColumnCuts (G : SimpleGraph V) (A U : Finset V) (F : V → V → V → Fin 5)
    (T : Finset (V × V)) (ω : V × V → ℝ) (η l : ℝ) (Z : V → Finset V) : Prop :=
  ∀ w, FrequencyCut U (Z w) (columnFrequency G A F T ω η w) l

theorem column_cuts (G : SimpleGraph V) (A U : Finset V) (F : V → V → V → Fin 5)
    (T : Finset (V × V)) (ω : V × V → ℝ) (η l : ℝ) :
    ∃ Z, ColumnCuts G A U F T ω η l Z := by
  choose Z hz using fun w => frequency_cut U (columnFrequency G A F T ω η w) l
  exact ⟨Z,hz⟩

theorem Ballots.column_paid (b : Ballots G A W R r F T ω δ)
    (e : Anchors G A X Y r) (sub : W ⊆ X) (wr : W ⊆ R) (hp : 0 < η)
    (cut : ColumnCuts G A U F T ω η (2*δ/η) Z)
    (pr : p ∈ R) (wm : w ∈ hits G W p) (vm : v ∈ hits G (Z w) p) :
    ((Z w).card:ℝ) ≤ (A.card:ℝ)-(hits G A p).card := by
  obtain ⟨ww,wp⟩ := hits_iff.mp wm
  obtain ⟨vz,vp⟩ := hits_iff.mp vm
  have price := b.column_price e sub pr (wr ww) ww wp.symm vp.symm hp
  linarith only [price,(cut w).high _ vz]

theorem Ballots.column_restore (b : Ballots G A W R r F T ω δ)
    (e : Anchors G A X Y r) (sub : W ⊆ X) (wr : W ⊆ R) (hp : 0 < η)
    (cut : ColumnCuts G A U F T ω η (2*δ/η) Z)
    (pr : p ∈ R) (wm : w ∈ hits G W p) (D : Finset V) :
    ((hits G A p).card:ℝ)+(hits G D p).card ≤ (A.card:ℝ)+(hits G (D \ Z w) p).card := by
  by_cases h : (hits G (Z w) p).Nonempty
  · obtain ⟨v,vm⟩ := h
    linarith only [b.column_paid e sub wr hp cut pr wm vm,hits_restore G (Z w) D p]
  · have sub' : hits G D p ⊆ hits G (D \ Z w) p := by
      intro z zm
      obtain ⟨zd,zp⟩ := hits_iff.mp zm
      exact hits_iff.mpr ⟨mem_sdiff.mpr ⟨zd,fun m => h ⟨z,hits_iff.mpr ⟨m,zp⟩⟩⟩,zp⟩
    exact add_le_add (hits_le G A p) (Nat.cast_le.mpr (card_le_card sub'))

theorem Ballots.column_internal (b : Ballots G A W R r F T ω δ)
    (e : Anchors G A X Y r) (s : Parts G A B C O q β r)
    (sub : W ⊆ X) (wr : W ⊆ R) (cr : C ⊆ R) (hp : 0 < η)
    (cut : ColumnCuts G A U F T ω η (2*δ/η) Z)
    (bd : B ⊆ D) (pc : p ∈ C) (wm : w ∈ hits G W p) :
    (A.card:ℝ)*q + r < (near G (D \ Z w) p).card := by
  rw [near_hits]
  have low := s.flip.deg_B pc
  have restore := b.column_restore e sub wr hp cut (cr pc) wm D
  have mono : ((hits G B p).card:ℝ) ≤ (hits G D p).card :=
    Nat.cast_le.mpr (card_le_card (hits_mono bd))
  linarith only [low,restore,mono]

end Erdos917.Profile
