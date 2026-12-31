import Erdos917.ProfileProbe

/-!
# Missing pairs across two nearly separated sets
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

/-- The number d is a bound on the degree into the opposite complement. -/
def SparseTo (G : SimpleGraph V) (P Y : Finset V) (d : ℝ) : Prop :=
  ∀ v ∈ P, ((hits G Y v).card:ℝ) ≤ d

theorem SparseTo.cost (e : SparseTo G P Y τ) :
    (P.card:ℝ)*(Y.card-τ) ≤ vacancies G P Y := by
  rw [vacancies_hits]
  have s := sum_le_sum (s := P) (fun v hv => sub_le_sub_left (e v hv) (Y.card:ℝ))
  rw [sum_const,nsmul_eq_mul] at s
  exact s

theorem SparseTo.shrink (e : SparseTo G P Y τ) (s : W ⊆ Y) :
    SparseTo G P W τ :=
  fun v hv => (Nat.cast_le.mpr (card_le_card (hits_mono s))).trans (e v hv)

theorem SparseTo.enlarge (e : SparseTo G P Y τ) (h : ((hits G Y v).card:ℝ) ≤ τ) :
    SparseTo G (insert v P) Y τ := by
  intro y ym
  rcases mem_insert.mp ym with rfl|m
  · exact h
  · exact e y m

theorem hits_restore (G : SimpleGraph V) (Q C : Finset V) (v : V) :
    ((hits G C v).card:ℝ) ≤ (hits G (C \ Q) v).card+((Q.card):ℝ) := by
  have a : hits G C v ⊆ hits G (C \ Q) v ∪ Q := by
    intro u m
    obtain ⟨uc,uv⟩ := hits_iff.mp m
    by_cases b : u ∈ Q
    · exact mem_union_right _ b
    · exact mem_union_left _ (hits_iff.mpr ⟨mem_sdiff.mpr ⟨uc,b⟩,uv⟩)
  exact_mod_cast (card_le_card a).trans (card_union_le _ _)

theorem sparse_cross (sub : P ⊆ B) (other : Q ⊆ C)
    (left : SparseTo G P (C \ Q) τ) (right : SparseTo G Q (B \ P) τ) :
    P.card*((C.card:ℝ)-Q.card-τ)+Q.card*((B.card:ℝ)-P.card-τ) ≤ vacancies G B C := by
  have a := left.cost.trans (vacancies_side (C := C) sdiff_subset)
  have b := right.cost.trans (vacancies_mono other)
  rw [card_remove other] at a
  rw [card_remove sub,vacancies_swap] at b
  exact (add_le_add a b).trans (vacancies_split sub).le

theorem sparse_seed (sub : P ⊆ B) (other : Q ⊆ C)
    (left : SparseTo G P C (τ+l)) (right : SparseTo G Q (B \ P) τ) :
    P.card*((C.card:ℝ)-(τ+l))+Q.card*((B.card:ℝ)-P.card-τ) ≤ vacancies G B C := by
  have b := right.cost.trans (vacancies_mono other)
  rw [card_remove sub,vacancies_swap] at b
  exact (add_le_add left.cost b).trans (vacancies_split sub).le

end Erdos917.Profile
