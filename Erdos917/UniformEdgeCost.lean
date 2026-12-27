import Erdos917.SparseFamilies
import Erdos917.CoverMatch

/-!
# Uniform control of common neighborhoods on original edges

Every edge on which the common-neighborhood estimate fails lies
entirely inside one small exceptional set. Indeed, split the
nonisolated vertices of the graph of failing edges into a largest
independent set and its complement. Every point in either part has
a neighbor across the partition. The two edge families may use
repeated second endpoints.
-/

namespace Erdos917.EdgeRows
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {U A : Finset V} {x : V}

def badGraph (G : SimpleGraph V) (k : ℕ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ Deficit k G x y
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.flip⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

noncomputable def incident (G : SimpleGraph V) (k : ℕ) :=
  univ.filter fun x => ∃ y, (badGraph G k).Adj x y

omit [Fintype V] in
theorem neighbor_in_stable (h : MaxStable G A U) (hx : x ∈ A \ U) :
    ∃ y ∈ U, G.Adj x y := by
  obtain ⟨mem,miss⟩ := mem_sdiff.mp hx
  by_contra! no
  have bound := h.best (insert x U) (insert_subset mem h.sub) (by
    intro u hu v hv e
    rcases mem_insert.mp hu with rfl | uin <;> rcases mem_insert.mp hv with rfl | vin
    · exact e.ne rfl
    · exact no v vin e
    · exact no u uin e.symm
    exact h.ind _ uin _ vin e)
  rw [card_insert_of_notMem miss] at bound
  omega

universe u

theorem few_incident (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V], N ≤ Fintype.card V →
      ∀ {G : SimpleGraph V}, EdgeCritical G 5 →
        ((incident G k).card : ℝ) ≤ ε * Fintype.card V := by
  obtain ⟨N,bound⟩ := small_families.{u} k (half_pos he)
  refine ⟨N,?_⟩
  intro V _ big G crit
  let B := badGraph G k
  let S := incident G k
  have part (I : Finset V) (cross : ∀ x ∈ I, ∃ y, B.Adj x y ∧ y ∉ I) :
      (I.card : ℝ) ≤ ε/2 * Fintype.card V := by
    have ex (x : V) : ∃ y, x ∈ I → B.Adj x y ∧ y ∉ I := by
      by_cases hx : x ∈ I
      · obtain ⟨y,hy⟩ := cross x hx
        exact ⟨y,fun _ => hy⟩
      exact ⟨x,fun h => (hx h).elim⟩
    choose p hp using ex
    have fam : Family G I p := ⟨fun x hx => (hp x hx).1.1,fun x hx => (hp x hx).2⟩
    exact bound big crit fam fun x hx => (hp x hx).1.2
  obtain ⟨U,h⟩ := maxStable_exists B S
  have left : (U.card : ℝ) ≤ ε/2 * Fintype.card V := by
    apply part
    intro x hx
    obtain ⟨y,hy⟩ := (mem_filter.mp (h.sub hx)).2
    exact ⟨y,hy,fun m => h.ind _ hx _ m hy⟩
  have right : ((S \ U).card : ℝ) ≤ ε/2 * Fintype.card V := by
    apply part
    intro x hx
    obtain ⟨y,hy,e⟩ := neighbor_in_stable h hx
    exact ⟨y,e,fun m => (mem_sdiff.mp m).2 hy⟩
  have eq : ((S \ U).card : ℝ) + U.card = S.card := by
    exact_mod_cast card_sdiff_add_card_eq_card h.sub
  change (S.card : ℝ) ≤ _
  linarith only [eq,left,right]

theorem uniform_cost {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V], N ≤ Fintype.card V →
      ∀ {G : SimpleGraph V}, EdgeCritical G 5 →
      ∃ Z : Finset V, (Z.card : ℝ) ≤ ε * Fintype.card V ∧
        ∀ x y, G.Adj x y → x ∉ Z →
          ((link G x y).card : ℝ)^2 ≤
            (∑ w ∈ link G x y, cost G 4 w) + ε * Fintype.card V ^ 2 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  have large := (div_lt_iff₀ he).mp hk
  have pos : 0 < (k : ℝ) := lt_trans (one_div_pos.mpr he) hk
  obtain ⟨N,bound⟩ := few_incident.{u} k he
  refine ⟨N,?_⟩
  intro V _ big G crit
  refine ⟨_,bound big crit,?_⟩
  intro x y e good
  have no : ¬Deficit k G x y := fun bad =>
    good (mem_filter.mpr ⟨mem_univ _,y,e,bad⟩)
  unfold Deficit at no
  apply le_of_mul_le_mul_left _ pos
  linarith only [not_lt.mp no,
    mul_le_mul_of_nonneg_right large.le (sq_nonneg (Fintype.card V : ℝ))]

end Erdos917.EdgeRows
