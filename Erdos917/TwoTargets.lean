import Erdos917.LossSide

/-!
# Two target sets on one shore

The reached set T and a largest witness set R need not be nested.
Charge the rows of T first. On the remaining rows every private
witness of R still supplies at least |R| - |T| - 1 missing pairs.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}
    {A T I : Finset V} {m i q : ℕ}

theorem WitnessSet.serving_target_rows (h : WitnessSet G F a A T) (le : F ≤ G)
    (ind : ∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y) :
    T.card * T.card ≤ holes F T ((absent F a \ A) ∩ contact G T) +
      (A \ I).card * T.card + T.card := by
  let E := externalHits G F a A T
  have sub : E ⊆ (absent F a \ A) ∩ contact G T := by
    intro p hp
    obtain ⟨mem,hits⟩ := mem_filter.mp hp
    exact mem_inter.mpr ⟨(mem_filter.mp mem).1,mem_contact.mpr hits⟩
  have cnt : T.card ≤ (A \ I).card + E.card :=
    (h.witness_rows le ind).trans (Nat.add_le_add_right (card_le_card (filter_subset _ _)) _)
  have few : E.card * (T.card-1) ≤ holes F T ((absent F a \ A) ∩ contact G T) := by
    rw [holes_reverse]
    apply le_trans _ (holes_mono (F := F) le_rfl sub (Subset.refl _))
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

theorem ShoreData.idle_target_rows (h : ShoreData G F a A m i q) (le : F ≤ G)
    (sub : T ⊆ A) (rep : WitnessSet G F a A T) (large : 3 ≤ A.card) :
    T.card * T.card + T.card * ((absent F a \ A) \ ((absent F a \ A) ∩ contact G T)).card ≤
    holes F T (absent F a \ A) + m * T.card + A.card := by
  let E := absent F a \ A
  let P := E ∩ contact G T
  have inc : P ⊆ E := inter_subset_left
  have len := card_le_card sub
  have fit : T.card * T.card ≤ holes F T P + m * T.card + A.card := by
    obtain ⟨I,s,eq⟩ := h.exactCover large
    have raw := rep.serving_target_rows le s.ind
    rw [eq] at raw
    exact raw.trans (Nat.add_le_add_left len _)
  have plain : T.card * (E \ P).card ≤ holes F T (E \ P) := by
    apply Eq.ge
    apply holes_full
    intro x hx p hp xp
    obtain ⟨mem,no⟩ := mem_sdiff.mp hp
    exact no (mem_inter.mpr ⟨mem,mem_contact.mpr ⟨x,hx,le xp.symm⟩⟩)
  have dis : Disjoint P (E \ P) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  have eq := holes_disjoint F T dis
  rw [union_sdiff_of_subset inc] at eq
  change T.card*T.card+T.card*(E \ P).card ≤ holes F T E + m*T.card + A.card
  omega

theorem remaining_rows (F : SimpleGraph V) (a : V) {R : Finset V}
    (sub : R ⊆ A) (T : Finset V) :
    (outsideRows F a A R).card * (R.card - T.card - 1) ≤ holes F (A \ T) (absent F a \ A) := by
  rw [holes_reverse]
  refine le_trans ?_ (holes_mono (F := F) le_rfl (show outsideRows F a A R ⊆ _ from filter_subset _ _) (Subset.refl _))
  have raw : (∑ _ ∈ outsideRows F a A R, (R.card - T.card - 1)) ≤
      ∑ p ∈ outsideRows F a A R, lackIn F (A \ T) p := by
    refine sum_le_sum fun p hp => ?_
    have pay := (mem_filter.mp hp).2
    have small : R.filter (fun y => ¬F.Adj p y) ⊆ T ∪ (A \ T).filter (fun y => ¬F.Adj p y) := by
      intro x hx
      obtain ⟨mem,off⟩ := mem_filter.mp hx
      by_cases hit : x ∈ T
      · exact mem_union_left _ hit
      exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨sub mem,hit⟩,off⟩)
    have bound := (card_le_card small).trans (card_union_le _ _)
    unfold lackIn at pay ⊢
    omega
  rw [sum_const,smul_eq_mul] at raw
  exact raw

theorem WitnessSet.remaining_payment {R : Finset V} (h : WitnessSet G F a A R)
    (le : F ≤ G) (ind : ∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y) (T : Finset V) :
    (R.card - (A \ I).card) * (R.card - T.card) ≤ holes F (A \ T) (absent F a \ A) + A.card := by
  have cnt := Nat.sub_le_iff_le_add.mpr ((h.external_count le ind).trans_eq (Nat.add_comm _ _))
  have pay := (Nat.mul_le_mul_right (R.card-T.card-1) cnt).trans (remaining_rows F a h.sub T)
  have raw := Nat.mul_le_mul_left (R.card - (A \ I).card)
    (show R.card-T.card ≤ R.card-T.card-1+1 by omega)
  have bound := card_le_card h.sub
  rw [mul_add,mul_one] at raw
  omega

end Erdos917