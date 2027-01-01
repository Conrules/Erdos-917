import Erdos917.VariationDistinct

/-!
# Discarding a set of full columns preserves the private choice bound
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge Draw Real
open Selector (Spot row link copies flagged trim mem_link trim_sub weight)

variable {V I : Type*} [Fintype V] {A N : V → Finset V} {R : V → V → Finset V}
  {k L H q n s v m : ℝ} {x y z : V} {t : ℕ} {f : I → V} {W : Finset V}
  {sym : ∀ x z, R x z = R z x}

def discard (N : V → Finset V) (B : Finset V) (x : V) := N x \ B

theorem discard_capacity [Fintype I] (h : Capacity N R I m) (hm : 0 ≤ m) (B : Finset V) :
    Capacity (discard N B) R I m := by
  intro f b
  by_cases all : ∀ i, f i ∉ B
  · have eq : core (discard N B) f = core N f := by
      ext x
      simp [core,discard,all]
    have e : tests (discard N B) R f = tests N R f := by
      funext x i
      simp only [tests,eq]
    rw [eq,e]
    exact h f b
  push Not at all
  obtain ⟨i,hi⟩ := all
  have none : core (discard N B) f = ∅ := by
    apply eq_empty_of_forall_notMem
    exact fun x hx => (mem_sdiff.mp ((mem_filter.mp hx).2 i)).2 hi
  simpa [chosen,none] using hm

theorem discard_dense {B : Finset V} (hL : 1 ≤ L)
    (dense : 3*(Fintype.card V:ℝ)^2 ≤ L*length N)
    (few : L*(B.card:ℝ) ≤ Fintype.card V) :
    2*(Fintype.card V:ℝ)^2 ≤ L*length (discard N B) := by
  have sub (x : V) : N x ⊆ discard N B x ∪ B := by
    intro u hu
    by_cases h : u ∈ B
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hu,h⟩)
  have e (x : V) : ((N x).card:ℝ) ≤ (discard N B x).card+(B.card:ℝ) := by
    exact_mod_cast (card_le_card (sub x)).trans (card_union_le _ _)
  have h := sum_le_sum (s:=univ) fun x _ => e x
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at h
  unfold length at dense ⊢
  linarith only [dense,mul_le_mul_of_nonneg_left h (zero_le_one.trans hL),
    mul_le_mul_of_nonneg_right few (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]

theorem discard_sub (N : V → Finset V) (R : V → V → Finset V) (B : Finset V)
    (L k : ℝ) (x : V) : trim (discard N B) R L k x ⊆ trim N R L k x := by
  intro u hu
  have e := mem_filter.mp hu
  exact mem_filter.mpr ⟨(mem_sdiff.mp e.1).1,e.2⟩

theorem discard_zero {u : V} {B : Finset V} (h : u ∈ B) (N : V → Finset V)
    (R : V → V → Finset V) (L k : ℝ) :
    trianglesAt (trim (discard N B) R L k) R u = 0 := by
  have miss (x : V) : u ∉ trim (discard N B) R L k x :=
    fun hx => (mem_sdiff.mp (trim_sub hx)).2 h
  simp [trianglesAt,triCell,mem_link,miss]

end

end Erdos917.Variation
