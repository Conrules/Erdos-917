import Erdos917.ProfileCuts
import Erdos917.ProfileTally

/-!
# Witness budgets in a six-critical graph with a palette of typical edges
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph ColumnElim

variable {V : Type*} {G : SimpleGraph V} {A B C O : Finset V} {x y : V}
  {f : V → Fin 5} {r μ g : ℕ}
  {seen large : B → Prop} {b : B} {a : A}
  {E : B → Prop} {R : Finset V} {M : B → Finset A}
  {F : B → A → V → Fin 5}
  {a₀ q β w : ℝ}

noncomputable def lossAt (G : SimpleGraph V) (μ g : ℕ) (M : B → Finset A) :=
  ColumnElim.allowance A.card g (30*(μ:ℝ)) (30*(μ:ℝ)) + 2*missedMarks (adjCols G A B) M

theorem Layout.center (h : Layout G A B C O r seen large) (p : Palette G A B C r seen M F)
    (crit : EdgeCritical G 5) (low : MatchingBound G μ) (hg : 1 ≤ g)
    (outside : (O.card:ℝ) ≤ w*A.card) (far : (C.card:ℝ) = (q+β)*A.card)
    (z : C) :
    Allows (adjCols G A B) (fun b => seen b ∧ z ∈ adjCols G C B b)
      w (q+β+w) (lossAt G μ g (keep G seen F M z)) := by
  let Mz := keep G seen F M z
  have sub (b : B) : Mz b ⊆ adjCols G A B b :=
    fun _ ha => p.sub b (mem_filter.mp ha).1
  refine ⟨Mz,O.card,(C ∪ O).card,30*μ,30*μ,g,sub,?_,?_,?_,hg,?_⟩
  · apply certified_test crit low sub
    intro b ok a ha
    obtain ⟨am,adj,col⟩ := p.keep_ok ok.1 ok.2 ha
    exact (p.view b ok.1 a am).center_cut crit h adj ok.1 ok.2 col
  · rwa [Fintype.card_coe]
  · have k : ((C ∪ O).card:ℝ) ≤ (C.card:ℝ)+O.card := by exact_mod_cast card_union_le C O
    rw [Fintype.card_coe]
    linarith only [k,far,outside]
  · rw [Fintype.card_coe]
    simp only [lossAt,Nat.cast_mul,Nat.cast_ofNat,le_refl,Mz]

theorem Layout.outside (h : Layout G A B C O r seen large) (p : Palette G A B C r seen M F)
    (crit : EdgeCritical G 5) (low : MatchingBound G μ) (hg : 1 ≤ g)
    (outside : (O.card:ℝ) ≤ w*A.card) :
    Allows (adjCols G A B) (fun b => seen b ∧ large b) w w (lossAt G μ g M) := by
  refine ⟨M,O.card,O.card,30*μ,30*μ,g,p.sub,?_,?_,?_,hg,?_⟩
  · apply certified_test crit low p.sub
    intro b ok a ha
    exact (p.view b ok.1 a ha).large_cut crit h (near_iff.mp (p.sub b ha)) ok.1 ok.2
  · rwa [Fintype.card_coe]
  · rwa [Fintype.card_coe]
  · rw [Fintype.card_coe]
    simp only [lossAt,Nat.cast_mul,Nat.cast_ofNat,le_refl]

theorem Palette.total_error (p : Palette G A B C r seen M F) (μ g : ℕ) :
    (∑ z : C, lossAt G μ g (keep G seen F M z)) ≤
      (C.card:ℝ)*lossAt G μ g M + 2*B.card*((A.card:ℝ)*r) := by
  unfold lossAt
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, ← Finset.mul_sum]
  linarith only [p.summed_loss]

end Erdos917.Profile
