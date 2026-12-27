import Erdos917.InternalRows
import Erdos917.ContactCost

/-!
# Exterior vertices with no target

An exterior vertex outside the service set misses every reached
target. This rectangle is disjoint from the rows paid by private
neighbors. We may therefore add it to the private-neighbor bound.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}
    {A T I : Finset V} {m i q : ℕ}

theorem WitnessSet.serving_rows (h : WitnessSet G F a A T) (le : F ≤ G)
    (ind : ∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y) :
    T.card * T.card ≤ holes F A ((absent F a \ A) ∩ contact G T) +
      (A \ I).card * T.card + T.card := by
  let E := externalHits G F a A T
  have sub : E ⊆ (absent F a \ A) ∩ contact G T := by
    intro p hp
    obtain ⟨mem,hits⟩ := mem_filter.mp hp
    exact mem_inter.mpr ⟨(mem_filter.mp mem).1,mem_contact.mpr hits⟩
  have cnt : T.card ≤ (A \ I).card + E.card :=
    (h.witness_rows le ind).trans (Nat.add_le_add_right (card_le_card (filter_subset _ _)) _)
  have few : E.card * (T.card-1) ≤ holes F A ((absent F a \ A) ∩ contact G T) := by
    rw [holes_reverse]
    apply le_trans _ (holes_mono (F := F) le_rfl sub h.sub)
    have rows : (∑ _ ∈ E, (T.card-1)) ≤ ∑ p ∈ E, lackIn F T p :=
      sum_le_sum fun p hp => Nat.sub_le_iff_le_add.mpr
        (mem_filter.mp (mem_filter.mp hp).1).2
    rw [sum_const,smul_eq_mul] at rows
    exact rows
  have l := Nat.mul_le_mul_right (T.card-1) cnt
  have r := Nat.mul_le_mul_left (A \ I).card (Nat.sub_le T.card 1)
  have b := Nat.mul_le_mul_left T.card (show T.card ≤ T.card-1+1 by omega)
  rw [mul_add,mul_one] at b
  rw [add_mul] at l
  omega

theorem ShoreData.idle_rows (h : ShoreData G F a A m i q) (le : F ≤ G)
    (sub : T ⊆ A) (rep : 3 ≤ A.card → WitnessSet G F a A T) :
    T.card * T.card + T.card * ((absent F a \ A) \ ((absent F a \ A) ∩ contact G T)).card ≤
    holes F A (absent F a \ A) + m * T.card + 2*A.card := by
  let E := absent F a \ A
  let P := E ∩ contact G T
  have inc : P ⊆ E := inter_subset_left
  have fit : T.card * T.card ≤ holes F A P + m * T.card + 2*A.card := by
    have len := card_le_card sub
    by_cases big : 3 ≤ A.card
    · obtain ⟨I,s,eq⟩ := h.exactCover big
      have raw := (rep big).serving_rows le s.ind
      rw [eq] at raw
      exact raw.trans (Nat.add_le_add_left (by omega) _)
    have bound : T.card * T.card ≤ 2 * A.card := Nat.mul_le_mul (by omega) len
    omega
  have plain : T.card * (E \ P).card ≤ holes F A (E \ P) := by
    apply le_trans _ (holes_mono (F := F) le_rfl sub (Subset.refl _))
    apply Eq.ge
    apply holes_full
    intro x hx p hp xp
    obtain ⟨mem,no⟩ := mem_sdiff.mp hp
    exact no (mem_inter.mpr ⟨mem,mem_contact.mpr ⟨x,hx,le xp.symm⟩⟩)
  have dis : Disjoint P (E \ P) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  have eq := holes_disjoint F A dis
  rw [union_sdiff_of_subset inc] at eq
  change T.card*T.card+T.card*(E \ P).card ≤ holes F A E + m*T.card + 2*A.card
  omega

noncomputable def idle (G F : SimpleGraph V) (a b c : V) :=
  (absent F a \ shore F a b c) \ service G F a b c

theorem idle_count (G F : SimpleGraph V) (a b c : V) :
    (idle G F a b c).card + (service G F a b c).card + (shore F a b c).card = lack F a := by
  have inc : shore F a b c ⊆ absent F a := fun _ hx =>
    (mem_absent F).mpr ((mem_shore F).mp hx).2.1
  have sub : service G F a b c ⊆ absent F a \ shore F a b c := inter_subset_left
  rw [idle,card_sdiff_add_card_eq_card sub,card_sdiff_add_card_eq_card inc]
  rfl

theorem ShoreData.idle_payment (h : ShoreData G F a (shore F a b c) m i q)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G) :
    ((reached G F a b c).card : ℝ) *
      ((reached G F a b c).card + ((idle G F a b c).card : ℝ) - m) ≤
    holes F (shore F a b c) (exterior F a b c) + 2*((shore F a b c).card : ℝ) := by
  let Y := shore F a b c
  let T := reached G F a b c
  have raw : (T.card : ℝ) * T.card + T.card * ((idle G F a b c).card : ℝ) ≤
      holes F Y (exterior F a b c) + m * (T.card : ℝ) + 2*Y.card := by
    exact_mod_cast h.idle_rows le inter_subset_left (t.reached_set crit nar le)
  unfold Y T at raw
  linarith only [raw]

end Erdos917
