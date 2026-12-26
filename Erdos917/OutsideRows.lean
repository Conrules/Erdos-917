import Erdos917.Threshold

/-!
# Nonedges to private witnesses outside a shore

An independent set of targets has one private witness per target.
For any vertex cover of the entire shore, at most its size can
be witnessed inside. Every external witness misses all but one
of the targets. The argument also works with the complement of
the target set itself as the cover.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c : V} {A T U : Finset V}

structure WitnessSet (G F : SimpleGraph V) (a : V) (A T : Finset V) : Prop where
  sub : T ⊆ A
  ind : ∀ x ∈ T, ∀ y ∈ T, ¬G.Adj x y
  witnesses : ∀ x ∈ T, ∃ p, ¬F.Adj a p ∧ G.Adj x p ∧ ∀ y ∈ T, G.Adj y p → y = x

noncomputable def activeTargets (G : SimpleGraph V) (A B : Finset V) :=
  A.filter (SeesEdge G B)

theorem Anchors.target_set {B : Finset V} (h : Anchors F a b c A B)
    (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G) (big : 3 ≤ A.card) :
    WitnessSet G F a A (activeTargets G A B) := by
  refine ⟨filter_subset _ _,?_,?_⟩
  · intro x hx y hy
    obtain ⟨u,s⟩ := mem_filter.mp hx
    obtain ⟨v,t⟩ := mem_filter.mp hy
    exact h.active_independent crit le nar big u v s t
  intro x hx
  obtain ⟨p,miss,adj,one⟩ := h.private_active crit le nar (mem_filter.mp hx).1
  exact ⟨p,miss,adj,fun y hy => one y (mem_filter.mp hy).1 (mem_filter.mp hy).2⟩

variable [Fintype V]

theorem AnchorTriple.touch_set (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) (big : 3 ≤ (shore F a b c).card) :
    WitnessSet G F a (shore F a b c) (touching F a b c) :=
  ⟨filter_subset _ _,fun _ hx _ hy => t.touch_independent crit nar le big hx hy,
    fun _ hx => t.touch_private crit nar le hx⟩

noncomputable def outsideRows (F : SimpleGraph V) (a : V) (A T : Finset V) :=
  (absent F a \ A).filter fun p => T.card ≤ lackIn F T p + 1

theorem WitnessSet.external_count (h : WitnessSet G F a A T) (le : F ≤ G)
    (ind : ∀ x ∈ U, ∀ y ∈ U, ¬G.Adj x y) :
    T.card ≤ (A \ U).card + (outsideRows F a A T).card := by
  choose p hp using fun x : T => h.witnesses x x.property
  have off (x : T) : p x ∉ T := fun hx => h.ind _ x.property _ hx (hp x).2.1
  let f (x : T) := if x.val ∈ U then p x else x.val
  have inj : Function.Injective f := by
    intro x y eq
    unfold f at eq
    split at eq <;> split at eq
    · exact Subtype.ext ((hp y).2.2 _ x.property (eq ▸ (hp x).2.1))
    · exact (off x (eq.symm ▸ y.property)).elim
    · exact (off y (eq ▸ x.property)).elim
    exact Subtype.ext eq
  have sub : univ.image f ⊆ (A \ U) ∪ outsideRows F a A T := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    unfold f
    split
    · rename_i hx
      by_cases mem : p x ∈ A
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem,fun hu => ind _ hx _ hu (hp x).2.1⟩)
      refine mem_union_right _ (mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨(mem_absent F).mpr (hp x).1,mem⟩,?_⟩)
      have s : T.erase x.val ⊆ T.filter (fun y => ¬F.Adj (p x) y) := by
        intro y hy
        obtain ⟨ne,ty⟩ := mem_erase.mp hy
        exact mem_filter.mpr ⟨ty,fun e => ne ((hp x).2.2 _ ty (le e.symm))⟩
      have bound := card_le_card s
      rw [card_erase_of_mem x.property] at bound
      unfold lackIn
      omega
    · rename_i hx
      exact mem_union_left _ (mem_sdiff.mpr ⟨h.sub x.property,hx⟩)
  have cnt := (card_le_card sub).trans (card_union_le _ _)
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at cnt
  exact cnt

theorem outside_payment (F : SimpleGraph V) (a : V) {A T : Finset V} (sub : T ⊆ A) :
    (outsideRows F a A T).card * (T.card - 1) ≤ holes F A (absent F a \ A) := by
  rw [holes_reverse]
  refine le_trans ?_ (holes_mono (F := F) le_rfl
    (show outsideRows F a A T ⊆ _ from filter_subset _ _) sub)
  have raw : (∑ _ ∈ outsideRows F a A T, (T.card - 1)) ≤
      ∑ p ∈ outsideRows F a A T, lackIn F T p := by
    refine sum_le_sum fun p hp => ?_
    exact Nat.sub_le_iff_le_add.mpr (mem_filter.mp hp).2
  rw [sum_const,smul_eq_mul] at raw
  exact raw

theorem WitnessSet.external_missing (h : WitnessSet G F a A T) (le : F ≤ G)
    (ind : ∀ x ∈ U, ∀ y ∈ U, ¬G.Adj x y) :
    T.card * T.card ≤ holes F A (absent F a \ A) + (A \ U).card * T.card + T.card := by
  have count := h.external_count le ind
  have pay := outside_payment F a h.sub
  have h₁ := Nat.mul_le_mul_right (T.card - 1) count
  have h₂ := Nat.mul_le_mul_left (A \ U).card (Nat.sub_le T.card 1)
  rw [add_mul] at h₁
  have h₃ := Nat.mul_le_mul_left T.card (show T.card ≤ T.card - 1 + 1 by omega)
  rw [mul_add,mul_one] at h₃
  omega

end Erdos917
