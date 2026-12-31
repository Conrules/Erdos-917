import Erdos917.ProfileScaledCut

/-!
# Bounding the full degree of a vertex with a small deficit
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
  {J : Finset V} {α₀ β₀ ρ ε : ℝ} {e : V × V}

def ScaledPlan (G : SimpleGraph V) (A U R : Finset V) (Z : V → Finset V) (t : ℝ) :=
  ∀ w, ScaledCut G A U (hits G R w) (Z w) t

theorem scaled_plan (G : SimpleGraph V) (A U R : Finset V) (pt : 0 ≤ t) :
    ∃ Z, ScaledPlan G A U R Z t := by
  choose Z h using fun w => scaled_cut G A U (hits G R w) pt
  exact ⟨Z,h⟩

theorem ScaledPlan.charge (c : ScaledPlan G A U R Z t)
    (outside : e.1 ∉ Z e.2) (pr : p ∈ R) (pw : G.Adj p e.2) :
    t*(hits G (leaveOut G A U R Z e) p).card+(hits G A p).card ≤ (A.card:ℝ) := by
  have h := (c e.2).remaining (hits_iff.mpr ⟨pr,pw⟩)
  simpa only [leaveOut,if_neg outside,kept] using h

theorem split_hits (G : SimpleGraph V) (L B : Finset V) (p : V) :
    ((hits G B p).card:ℝ) ≤ (hits G (B \ L) p).card + ((hits G L p).card:ℝ) := by
  have inc : hits G B p ⊆ hits G (B \ L) p ∪ hits G L p := by
    intro u um
    obtain ⟨ub,up⟩ := hits_iff.mp um
    by_cases h : u ∈ L
    · exact mem_union_right _ (hits_iff.mpr ⟨h,up⟩)
    exact mem_union_left _ (hits_iff.mpr ⟨mem_sdiff.mpr ⟨ub,h⟩,up⟩)
  exact_mod_cast (card_le_card inc).trans (card_union_le _ _)

theorem ScaledPlan.restore (c : ScaledPlan G A U R Z t)
    (outside : e.1 ∉ Z e.2) (pr : p ∈ R) (pw : G.Adj p e.2) (B : Finset V) :
    t*(hits G B p).card+(hits G A p).card ≤
      (A.card:ℝ)+t*(hits G (B \ leaveOut G A U R Z e) p).card := by
  have h := c.charge outside pr pw
  have total := split_hits G (leaveOut G A U R Z e) B p
  linarith only [h,mul_le_mul_of_nonneg_left total (c e.2).positive]

theorem scaled_degree {a b n k t q ρ ε : ℝ}
    (ht : 1 < t) (high : n+q ≤ a+b+ρ)
    (cost : t*b+a ≤ n+t*k) (cap : t*(k-q)+ρ ≤ (t-1)*ε) :
    b ≤ q+ε := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht)
  linarith only [high,cost,cap]

theorem ScaledPlan.full_degree (c : ScaledPlan G A U R Z t)
    (outside : e.1 ∉ Z e.2) (pr : p ∈ R) (pw : G.Adj p e.2)
    (ht : 1 < t)
    (high : (A.card:ℝ)+g ≤ (hits G A p).card+((hits G B p).card:ℝ)+ρ)
    (cap : t*(((hits G (B \ leaveOut G A U R Z e) p).card:ℝ)-g)+ρ ≤ (t-1)*ε) :
    ((hits G B p).card:ℝ) ≤ g+ε :=
  scaled_degree ht high (c.restore outside pr pw B) cap

theorem ScaledPlan.internal (c : ScaledPlan G A U R Z t)
    (outside : e.1 ∉ Z e.2) (pr : p ∈ R) (pw : G.Adj p e.2)
    (ht : 1 ≤ t) (s : Parts G A B C O q θ r) (pc : p ∈ C) :
    A.card*q+r < ((hits G (B \ leaveOut G A U R Z e) p).card:ℝ) := by
  have d := c.charge outside pr pw
  have total := split_hits G (leaveOut G A U R Z e) B p
  have mono := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ)
    (hits G (leaveOut G A U R Z e) p).card) ht
  linarith only [s.flip.deg_B pc,total,mono,d]

end Erdos917.Profile
