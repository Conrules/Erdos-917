import Erdos917.ProfileColumnTotal
import Erdos917.ProfileColumnFund

/-!
# The greatest charge over the contacted columns and the original degrees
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

theorem Ballots.column_charge (b : Ballots G A W R r F T ω δ)
    (e : Anchors G A X Y r) (sub : W ⊆ X) (wr : W ⊆ R) (hp : 0 < η)
    (cut : ColumnCuts G A U F T ω η (2*δ/η) Z)
    (pr : p ∈ R) (D : Finset V) (ν : ℕ) :
    columnCharge G (fun w => D \ Z w) W ν p ≤
      ν + A.card - ((hits G A p).card+(hits G D p).card) := by
  apply columnCharge_le
  intro w wm
  have restore : (hits G A p).card+(hits G D p).card ≤ A.card+(hits G (D \ Z w) p).card :=
    by exact_mod_cast b.column_restore e sub wr hp cut pr wm D
  change contact G (D \ Z w) ν p ≤ _
  rw [contact,near_hits]
  split <;> omega

theorem Ballots.column_fund (b : Ballots G A W R r F T ω δ)
    (e : Anchors G A X Y r) (sub : W ⊆ X) (wr : W ⊆ R) (hp : 0 < η)
    (cut : ColumnCuts G A U F T ω η (2*δ/η) Z)
    (D O : Finset V) (ν : ℕ) :
    columnFund G (fun w => D \ Z w) W O ν ≤
      ∑ p : O, if p.val ∈ R then
        ν + A.card - ((hits G A p.val).card+(hits G D p.val).card) else ν := by
  apply sum_le_sum
  intro p _
  split
  · rename_i m
    exact b.column_charge e sub wr hp cut m D ν
  exact columnCharge_cap _ _ _ _ _

theorem Ballots.column_cutoff (b : Ballots G A W R r F T ω δ)
    (e : Anchors G A X Y r) (sub : W ⊆ X) (wr : W ⊆ R)
    (adj : ∀ a ∈ T, G.Adj a.1 a.2)
    (pos : ∀ w ∈ W, 0 ≤ ϕ w) (unit : (∑ w ∈ W, ϕ w) ≤ 1)
    (cap : ∀ a ∈ T, ω a ≤ ϕ a.2) (hp : 0 < η)
    (D U : Finset V) (ν : ℕ) :
    ∃ Z, ColumnCuts G A U F T ω η (2*δ/η) Z ∧
      ((ν:ℝ)-r)*(∑ a ∈ T, ω a) ≤
        (∑ a ∈ T, (targetRequest G F D U (Z a.2) ν r a:ℝ)*ω a) +
          vacancies G A D + (U.card*(A.card*η) + ((U.card:ℝ)+2*δ/η+1)^2/4) ∧
      ∀ p ∈ R, columnCharge G (fun w => D \ Z w) W ν p ≤
        ν + A.card - ((hits G A p).card+(hits G D p).card) := by
  obtain ⟨Z,h⟩ := column_cuts G A U F T ω η (2*δ/η)
  exact ⟨Z,h,b.column_request adj pos unit cap hp h D ν,
    fun _ m => b.column_charge e sub wr hp h m D ν⟩

end Erdos917.Profile
