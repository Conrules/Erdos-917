import Erdos917.ProfileContactSum
import Erdos917.ProfileSpineBound

/-!
# Low degrees on the opposite retained side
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
  {c₁ c₂ c₃ : V → V} {e : V × V} {ρ ξ ℓ γ : ℝ}
  {j₀ : ℕ} {S₁ S₂ D₀ : Finset V} {w₀ : V}

/-- Exceptional columns with at most the trace bound of retained neighbors. -/
noncomputable def lowColumns (G : SimpleGraph V) (P Y : Finset V) (r : ℕ) :=
  P.filter (fun b => (hits G Y b).card ≤ r)

theorem low_mem : b ∈ lowColumns G P Y r ↔ b ∈ P ∧ (hits G Y b).card ≤ r :=
  mem_filter

theorem low_sub : lowColumns G P Y r ⊆ P :=
  filter_subset _ _

theorem low_sparse (G : SimpleGraph V) (P Y : Finset V) (r : ℕ) :
    SparseTo G (lowColumns G P Y r) Y r :=
  fun _ h => Nat.cast_le.mpr (low_mem.mp h).2

theorem low_large (bm : b ∈ P) (out : b ∉ lowColumns G P Y r) :
    (r:ℝ) < (hits G Y b).card := by
  exact Nat.cast_lt.mpr (lt_of_not_ge (fun h => out (low_mem.mpr ⟨bm,h⟩)))

theorem Parts.exceptional_degree (s : Parts G A B C O q β r)
    (h : SparsePair G B C (A.card*q) P Q) (zm : z ∈ Q) :
    (A.card:ℝ)+r < ((hits G A z).card:ℝ)+P.card := by
  linarith only [s.flip.deg_B (h.right zm),h.toB z zm,hits_partition G z h.left,hits_le G P z]

theorem Probe.column_bound (s : Probe G A B C O R q β r d)
    (sub : L ⊆ R) (size : L.card ≤ 4) (ax : D ⊆ A) (enough : r < D.card)
    (ut : U ⊆ B ∪ C)
    (none : ∀ x ∈ D, ∀ v ∈ U, ¬Pass G r L x v) :
    (U.card:ℝ) ≤ A.card*q := by
  by_contra! big
  obtain ⟨x,xm,v,_,_,vm,t⟩ := s.ready.sample (W := fun v => v ∈ U)
    sub size s.small ax enough (fun x xm => by
      refine ⟨U ∩ hits G (B ∪ C) x,inter_subset_right,?_,fun _ h => (mem_inter.mp h).1⟩
      have h := meet_size (W := hits G (B ∪ C) x) ut hits_sub
      rw [card_union_of_disjoint s.parts.shore_disjoint,Nat.cast_add] at h
      have e : (r:ℝ) < (U ∩ hits G (B ∪ C) x).card := by
        linarith only [h,big,s.parts.row_hits (ax xm),s.parts.side,s.parts.other]
      exact_mod_cast e)
  exact none x xm v vm t

theorem Probe.small_fiber (s : Probe G A B C O R q β r d)
    (sub : L ⊆ R) (size : L.card ≤ 4)
    (ut : U ⊆ B ∪ C) (big : r < U.card)
    (none : ∀ x ∈ D, ∀ v ∈ U, ¬Pass G r L x v) :
    ∃ v ∈ U, (D ∩ hits G A v).card ≤ r := by
  by_contra! allbig
  obtain ⟨v,vm,x,xm,t⟩ := s.ready.sample_col sub size s.small ut big
    (fun u => D ∩ hits G A u) (fun u um => ⟨inter_subset_right,allbig u um⟩)
  exact none x (mem_inter.mp xm).1 v vm t

end Erdos917.Profile
