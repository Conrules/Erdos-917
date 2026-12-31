import Erdos917.ProfileWeights
import Erdos917.ProfileFixed
import Erdos917.ProfileFrequency

/-!
# Counting a principal color in a weighted list of deletions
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

/-- Weights with row sums at most one. Each retained vertex can fail its
two principal color tests on targets of total weight at most δ. -/
structure Ballots (G : SimpleGraph V) (A W R : Finset V) (r : ℕ)
    (F : V → V → V → Fin 5) (T : Finset (V × V)) (ω : V × V → ℝ) (δ : ℝ) : Prop where
  rectangle : T ⊆ A ×ˢ W
  color : ∀ e ∈ T, Dye G e.1 e.2 r (F e.1 e.2)
  pos : ∀ e ∈ T, 0 ≤ ω e
  unit : ∀ x, votes T ω (fun e => e.1 = x) ≤ 1
  loss : ∀ z ∈ R, votes T ω (fun e => ¬Follows G e.1 e.2 (F e.1 e.2) z) ≤ δ

def reversedAt (G : SimpleGraph V) (F : V → V → V → Fin 5) (v : V) (e : V × V) : Prop :=
  G.Adj v e.1 ∧ F e.1 e.2 v = 2

noncomputable def frequency (G : SimpleGraph V) (F : V → V → V → Fin 5)
    (T : Finset (V × V)) (ω : V × V → ℝ) (v : V) :=
  votes T ω (reversedAt G F v)

noncomputable def reversedSet (G : SimpleGraph V) (F : V → V → V → Fin 5)
    (U : Finset V) (e : V × V) :=
  U.filter fun v => reversedAt G F v e

theorem frequency_sum (G : SimpleGraph V) (F : V → V → V → Fin 5)
    (T : Finset (V × V)) (ω : V × V → ℝ) (U : Finset V) :
    (∑ v ∈ U, frequency G F T ω v) =
    ∑ e ∈ T, ((reversedSet G F U e).card:ℝ)*ω e :=
  votes_fubini T ω U (reversedAt G F)

theorem Ballots.missing (b : Ballots G A W R r F T ω δ) (p : V) :
    votes T ω (fun e => ¬G.Adj p e.1) ≤ (A.card:ℝ)-(hits G A p).card := by
  have m := votes_rows b.pos Prod.fst b.unit (A \ hits G A p)
  rw [card_sdiff_of_subset hits_sub,Nat.cast_sub (card_le_card hits_sub)] at m
  apply le_trans _ m
  apply votes_mono b.pos
  intro e em ne
  exact mem_sdiff.mpr ⟨(mem_product.mp (b.rectangle em)).1,fun h => ne (hits_iff.mp h).2.symm⟩

theorem Ballots.failure (b : Ballots G A W R r F T ω δ) (pr : p ∈ R) :
    votes T ω (fun e => ¬(G.Adj p e.1 ∧ Follows G e.1 e.2 (F e.1 e.2) p)) ≤
      (A.card:ℝ)-(hits G A p).card+δ := by
  refine (votes_cover b.pos ?_).trans (add_le_add (b.missing p) (b.loss p pr))
  intro e _ bad
  exact or_iff_not_imp_left.mpr fun h t => bad ⟨not_not.mp h,t⟩

theorem ballots_of_stable [Fintype V] (h : Stable G R r s F)
    (sub : T ⊆ A ×ˢ W) (color : ∀ e ∈ T, Dye G e.1 e.2 r (F e.1 e.2))
    (pos : ∀ e ∈ T, 0 ≤ ω e) (unit : ∀ x, votes T ω (fun e => e.1 = x) ≤ 1)
    (cap : ∀ e ∈ T, ω e ≤ t) (tp : 0 ≤ t) :
    Ballots G A W R r F T ω (s*t) := by
  refine ⟨sub,color,pos,unit,?_⟩
  intro z zm
  have a := h z zm
  rw [tally_filter] at a
  refine (votes_mono pos (Q := lostTest G r F z) (fun e et ne => ⟨color e et,ne⟩)).trans ?_
  refine (votes_cap cap _).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((card_le_card ?_).trans a)) tp)
  exact filter_subset_filter _ (subset_univ _)

theorem FrequencyCut.weighted (c : FrequencyCut U K (frequency G F T ω) l) :
    4*(∑ e ∈ T, ((reversedSet G F (U \ K) e).card:ℝ)*ω e) ≤
      ((U.card:ℝ)+l+1)^2 := by
  rw [← frequency_sum]
  exact c.quadratic

end Erdos917.Profile
