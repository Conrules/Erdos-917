import Erdos917.ProfileContactCut

/-!
# A per-entry removal plan controlled by one choice per column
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
  {J D₁ D₂ : Finset V} {d₀ : V → ℕ}

def ContactPlan (G : SimpleGraph V) (A U R : Finset V) (Z : V → Finset V) :=
  ∀ w, ContactCut G A U (hits G R w) (Z w)

theorem contact_plan (G : SimpleGraph V) (A U R : Finset V) :
    ∃ Z, ContactPlan G A U R Z := by
  choose Z h using fun w => contact_cut G A U (hits G R w)
  exact ⟨Z,h⟩

noncomputable def kept (G : SimpleGraph V) (A U R : Finset V) (Z : V → Finset V) (w : V) :=
  sheltered G A U (hits G R w) (Z w)

noncomputable def surplus (G : SimpleGraph V) (A U R : Finset V) (Z : V → Finset V) (w : V) :=
  (kept G A U R Z w).card-(Z w).card

noncomputable def leaveOut (G : SimpleGraph V) (A U R : Finset V)
    (Z : V → Finset V) (e : V × V) : Finset V :=
  if e.1 ∈ Z e.2 then U else U \ kept G A U R Z e.2

noncomputable def discount (G : SimpleGraph V) (A U R : Finset V)
    (Z : V → Finset V) (e : V × V) : ℕ :=
  if e.1 ∈ Z e.2 then surplus G A U R Z e.2 else 0

theorem leaveOut_sub (e : V × V) : leaveOut G A U R Z e ⊆ U := by
  unfold leaveOut
  split
  · exact Subset.refl _
  exact sdiff_subset

theorem ContactPlan.cap (c : ContactPlan G A U R Z) (w : V) :
    (Z w).card+surplus G A U R Z w ≤ U.card := by
  have le : (Z w).card ≤ (kept G A U R Z w).card := (c w).size
  rw [surplus,Nat.add_sub_of_le le]
  exact card_le_card sheltered_sub

theorem ContactPlan.charge (c : ContactPlan G A U R Z) (e : V × V)
    (pr : p ∈ R) (pw : G.Adj p e.2) :
    (hits G (leaveOut G A U R Z e) p).card+(hits G A p).card ≤
      A.card+discount G A U R Z e := by
  have pm : p ∈ hits G R e.2 := hits_iff.mpr ⟨pr,pw⟩
  simp only [leaveOut,discount]
  split
  · have h := (c e.2).excess pm
    rw [surplus,kept]
    omega
  · rw [add_zero]
    exact (c e.2).remaining pm

theorem ContactPlan.restore (c : ContactPlan G A U R Z) (e : V × V)
    (pr : p ∈ R) (pw : G.Adj p e.2) (D : Finset V) :
    (hits G A p).card+(hits G D p).card ≤
      A.card+(hits G (D \ leaveOut G A U R Z e) p).card+discount G A U R Z e := by
  have a := c.charge e pr pw
  let L := leaveOut G A U R Z e
  have inc : hits G D p ⊆ hits G (D \ L) p ∪ hits G L p := by
    intro u um
    obtain ⟨ud,up⟩ := hits_iff.mp um
    by_cases h : u ∈ L
    · exact mem_union_right _ (hits_iff.mpr ⟨h,up⟩)
    exact mem_union_left _ (hits_iff.mpr ⟨mem_sdiff.mpr ⟨ud,h⟩,up⟩)
  have ex := (card_le_card inc).trans (card_union_le _ _)
  dsimp only [L] at ex
  omega

theorem ContactPlan.internal (c : ContactPlan G A U R Z) (s : Parts G A B C O q β r)
    (cr : C ⊆ R) (bd : B ⊆ D) (pc : p ∈ C) (e : V × V) (pw : G.Adj p e.2) :
    (A.card:ℝ)*q + r <
      (near G (D \ leaveOut G A U R Z e) p).card+(discount G A U R Z e:ℝ) := by
  rw [near_hits]
  have low := s.flip.deg_B pc
  have res := Nat.cast_le (α := ℝ) |>.mpr (c.restore e (cr pc) pw D)
  simp only [Nat.cast_add] at res
  have mono : ((hits G B p).card:ℝ) ≤ (hits G D p).card :=
    Nat.cast_le.mpr (card_le_card (hits_mono bd))
  linarith only [low,res,mono]

end Erdos917.Profile
