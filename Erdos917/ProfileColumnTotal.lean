import Erdos917.ProfileColumnSum

/-!
# The total request for separate frequency thresholds at the columns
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

theorem Ballots.column_reversals (b : Ballots G A W R r F T ω δ)
    (adj : ∀ e ∈ T, G.Adj e.1 e.2)
    (pos : ∀ w ∈ W, 0 ≤ ϕ w) (unit : (∑ w ∈ W, ϕ w) ≤ 1)
    (cap : ∀ e ∈ T, ω e ≤ ϕ e.2) (hp : 0 < η)
    (cut : ColumnCuts G A U F T ω η l Z) :
    (∑ e ∈ T, ((reversedSet G F (U \ Z e.2) e).card:ℝ)*ω e) ≤
      U.card*(A.card*η) + ((U.card:ℝ)+l+1)^2/4 := by
  let P (v : V) (e : V × V) := v ∉ Z e.2 ∧ reversedAt G F v e
  have bound (v : V) : votes T ω (P v) ≤
      A.card*η + votes T ω (heavyAt G A F T ω η Z v) := by
    have rare := b.light_cost η v
    rw [max_eq_left hp.le] at rare
    refine (votes_cover b.pos ?_).trans (add_le_add rare le_rfl)
    intro e em h
    by_cases z : e.1 ∈ heavyRows G A F T ω η v
    · exact .inr ⟨h.1,mem_inter.mpr ⟨z,hits_iff.mpr
        ⟨(mem_product.mp (b.rectangle em)).1,adj e em⟩⟩⟩
    exact .inl ⟨h.2,z⟩
  have raw := sum_le_sum (s := U) (fun v _ => bound v)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,votes_fubini] at raw
  apply le_trans _ (raw.trans (add_le_add le_rfl (b.cut_cost pos unit cap cut)))
  apply le_of_eq
  refine sum_congr rfl fun e _ => congrArg (fun S : Finset V => (S.card:ℝ)*ω e) ?_
  ext v
  simp only [P,reversedSet,mem_filter,mem_sdiff,and_assoc]

theorem missing_subset (G : SimpleGraph V) (x : V) (sub : L ⊆ D) :
    (L.card:ℝ)-(hits G L x).card ≤ D.card-(hits G D x).card := by
  have inc : L \ hits G L x ⊆ D \ hits G D x := by
    intro v vm
    obtain ⟨m,no⟩ := mem_sdiff.mp vm
    exact mem_sdiff.mpr ⟨sub m,fun h => no (hits_iff.mpr ⟨m,(hits_iff.mp h).2⟩)⟩
  have raw := Nat.cast_le (α := ℝ) |>.mpr (card_le_card inc)
  rw [card_sdiff_of_subset hits_sub,card_sdiff_of_subset hits_sub,
    Nat.cast_sub (card_le_card hits_sub),Nat.cast_sub (card_le_card hits_sub)] at raw
  exact raw

theorem Ballots.column_request (b : Ballots G A W R r F T ω δ)
    (adj : ∀ e ∈ T, G.Adj e.1 e.2)
    (pos : ∀ w ∈ W, 0 ≤ ϕ w) (unit : (∑ w ∈ W, ϕ w) ≤ 1)
    (cap : ∀ e ∈ T, ω e ≤ ϕ e.2) (hp : 0 < η)
    (cut : ColumnCuts G A U F T ω η l Z) (D : Finset V) (ν : ℕ) :
    ((ν:ℝ)-r)*(∑ e ∈ T, ω e) ≤
      (∑ e ∈ T, (targetRequest G F D U (Z e.2) ν r e:ℝ)*ω e) +
        vacancies G A D + (U.card*(A.card*η) + ((U.card:ℝ)+l+1)^2/4) := by
  have h := sum_le_sum (s := T) (fun e em =>
    mul_le_mul_of_nonneg_right (request_point G F D U (Z e.2) ν r e) (b.pos e em))
  simp only [add_mul,sum_add_distrib] at h
  rw [Finset.mul_sum]
  refine h.trans (add_le_add (add_le_add le_rfl ?_) (b.column_reversals adj pos unit cap hp cut))
  exact (sum_le_sum fun e em => mul_le_mul_of_nonneg_right
    (missing_subset G e.1 sdiff_subset) (b.pos e em)).trans (b.row_cost D)

end Erdos917.Profile
