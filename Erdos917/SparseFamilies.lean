import Erdos917.EdgeDeficit
import Erdos917.HeavyRows

/-!
# Bounding all index sets with exceptional common neighborhoods

A large deficit forces a loss of many incidences in every row.
After counting deleted incidences and failed deletions separately
we obtain a bound uniform in the choice of the edges.
-/

namespace Erdos917.EdgeRows
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {I : Finset V} {p : V → V}
    {k : ℕ}

theorem Family.small (h : Family G I p) (crit : EdgeCritical G 5)
    (n : 0 < Fintype.card V) (bad : ∀ x ∈ I, Deficit k G x (p x))
    {B : Finset (V × V)}
    (budget : ∀ S, PrivateIn (both G p) (fun a b => both G p a b ∧ (a,b) ∉ B) S →
      Fintype.card V * S.card ≤ B.card) :
    Fintype.card V * I.card ≤ 2*k*(1+k)*B.card := by
  let D := fun a b => both G p a b ∧ (a,b) ∉ B
  have few := h.failure_budget crit n (D := D) (fun _ _ e => e.1)
    (fun x hx => (bad x hx).rich) budget
  have first : ∑ x ∈ I, (markedRow B x).card ≤ B.card := by
    refine (sum_le_sum_of_subset (subset_univ I)).trans_eq ?_
    simp only [markedRow,card_filter,← Fintype.sum_prod_type']
    simp
  have each (x : V) (hx : x ∈ I) :
      Fintype.card V ≤ 2*k*((markedRow B x).card + (failures G p D x).card) := by
    let A := link G x (p x)
    let R := markedRow B x ∪ failures G p D x
    let U := A \ R
    have sub : U ⊆ A := sdiff_subset
    have good (z : V) (hz : z ∈ U) : D x z ∧ fits G D x z := by
      obtain ⟨inA,out⟩ := mem_sdiff.mp hz
      refine ⟨⟨mem_link.mp inA,fun hb => out (mem_union.mpr
        (Or.inl (mem_filter.mpr ⟨mem_univ _,hb⟩)))⟩,?_⟩
      by_contra no
      exact out (mem_union.mpr (Or.inr (mem_filter.mpr ⟨inA,no⟩)))
    have off : TwoOff G x U := by
      refine ⟨fun z hz => (good z hz).1.1.1,?_⟩
      intro z hz
      obtain ⟨f,P,hf,small,mem⟩ := (good z hz).2
      exact ⟨f,P,hf,small,fun y hy => mem y (good y hy).1⟩
    have count : A.card ≤ U.card + R.card := card_le_card_sdiff_add_card
    apply ((bad x hx).gap crit sub off).trans
    apply Nat.mul_le_mul_left
    exact (Nat.sub_le_iff_le_add'.mpr count).trans (card_union_le _ _)
  have all := sum_le_sum each
  rw [sum_const,smul_eq_mul,mul_comm,← mul_sum,sum_add_distrib] at all
  refine all.trans ?_
  calc
    _ ≤ 2*k*(B.card+k*B.card) := Nat.mul_le_mul_left _ (Nat.add_le_add first few)
    _ = _ := by ring

universe u

theorem small_families (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V], N ≤ Fintype.card V →
      ∀ {G : SimpleGraph V}, EdgeCritical G 5 →
      ∀ {I : Finset V} {p : V → V}, Family G I p →
      (∀ x ∈ I, Deficit k G x (p x)) → (I.card : ℝ) ≤ ε * Fintype.card V := by
  let r := 2*k*(1+k)
  obtain ⟨N,lim⟩ := trimPrivate.{u} (show 0 < ε / ((r : ℝ)+1) by positivity)
  refine ⟨max N 1,?_⟩
  intro V _ big G crit I p fam bad
  obtain ⟨B,b,hb⟩ := lim ((le_max_left _ _).trans big) (both G p)
  have n : 0 < Fintype.card V := (le_max_right _ _).trans big
  have pos : 0 < (Fintype.card V : ℝ) := by exact_mod_cast n
  have raw : (Fintype.card V : ℝ)*I.card ≤ r*(B.card : ℝ) := by
    exact_mod_cast fam.small crit n bad hb
  rw [div_mul_eq_mul_div] at b
  have w := (lt_div_iff₀ (by positivity : 0 < (r : ℝ)+1)).mp b
  apply le_of_mul_le_mul_left _ pos
  linarith only [raw,w,Nat.cast_nonneg (α := ℝ) B.card]

end Erdos917.EdgeRows
