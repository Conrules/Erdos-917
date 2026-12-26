import Erdos917.OutsideRows
import Erdos917.ShoreCost

/-!
# Accounting for the internal witnesses

If a target is in the cover, use the target itself. If its private
neighbor is in the cover, use that neighbor instead. Either choice
misses all but at most one element of the target set. The remaining
witnesses are exterior vertices that actually see a target.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a x : V}
    {A T U : Finset V} {g : V → Fin 5}

noncomputable def lowRows (F : SimpleGraph V) (B T : Finset V) :=
  B.filter fun p => T.card ≤ lackIn F T p + 1

noncomputable def externalHits (G F : SimpleGraph V) (a : V) (A T : Finset V) :=
  (outsideRows F a A T).filter fun p => ∃ x ∈ T, G.Adj p x

theorem WitnessSet.witness_rows (h : WitnessSet G F a A T) (le : F ≤ G)
    (ind : ∀ x ∈ U, ∀ y ∈ U, ¬G.Adj x y) :
    T.card ≤ (lowRows F (A \ U) T).card + (externalHits G F a A T).card := by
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
  have sub : univ.image f ⊆ lowRows F (A \ U) T ∪ externalHits G F a A T := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    unfold f
    split
    · rename_i hx
      have s : T.erase x.val ⊆ T.filter (fun y => ¬F.Adj (p x) y) := by
        intro y hy
        obtain ⟨ne,ty⟩ := mem_erase.mp hy
        exact mem_filter.mpr ⟨ty,fun e => ne ((hp x).2.2 _ ty (le e.symm))⟩
      have bound := card_le_card s
      rw [card_erase_of_mem x.property] at bound
      have few : T.card ≤ lackIn F T (p x) + 1 := by unfold lackIn; omega
      by_cases mem : p x ∈ A
      · exact mem_union_left _ (mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨mem,fun hu => ind _ hx _ hu (hp x).2.1⟩,few⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨(mem_absent F).mpr (hp x).1,mem⟩,few⟩,x,x.property,(hp x).2.1.symm⟩)
    · rename_i hx
      refine mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨h.sub x.property,hx⟩,?_⟩)
      have sub : T ⊆ T.filter (fun y => ¬F.Adj x.val y) :=
        fun y hy => mem_filter.mpr ⟨hy,fun e => h.ind _ x.property y hy (le e)⟩
      exact (card_le_card sub).trans (Nat.le_add_right _ _)
  have cnt := (card_le_card sub).trans (card_union_le _ _)
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at cnt
  exact cnt


omit [Fintype V] in
theorem MaxStable.row_floor (h : MaxStable G A U)
    (bin : BinaryOn G A g) (le : F ≤ G) (hx : x ∈ A) :
    (A \ U).card ≤ lackIn F A x := by
  have ind : ∀ y ∈ A.filter (F.Adj x), ∀ z ∈ A.filter (F.Adj x), ¬G.Adj y z := by
    intro y hy z hz yz
    obtain ⟨ay,xy⟩ := mem_filter.mp hy
    obtain ⟨az,xz⟩ := mem_filter.mp hz
    exact bin.proper _ az _ ay yz.symm
      ((bin.switch ay hx az (le xz)).mpr (bin.proper _ hx _ ay (le xy)))
  have bound := h.best _ (filter_subset _ _) ind
  have eq := card_filter_add_card_filter_not (s := A) (F.Adj x)
  have count := card_sdiff_add_card_eq_card h.sub
  unfold lackIn
  omega

omit [Fintype V] in
theorem MaxStable.internal_rows (h : MaxStable G A U)
    (bin : BinaryOn G A g) (le : F ≤ G) {T : Finset V} (sub : T ⊆ A) :
    (A \ U).card * (A \ U).card + (lowRows F (A \ U) T).card * T.card ≤
      holes F (A \ U) A + (lowRows F (A \ U) T).card * ((A \ U).card + 1) := by
  let C := A \ U
  let P := lowRows F C T
  have inc : P ⊆ C := filter_subset _ _
  have low := sum_le_sum (s := C \ P) fun x hx =>
    h.row_floor bin le (mem_sdiff.mp (mem_sdiff.mp hx).1).1
  have high : (∑ _ ∈ P, T.card) ≤ ∑ p ∈ P, (lackIn F A p + 1) := by
    apply sum_le_sum
    intro p hp
    have weak : lackIn F T p ≤ lackIn F A p :=
      card_le_card (filter_subset_filter _ sub)
    exact (mem_filter.mp hp).2.trans (Nat.add_le_add_right weak 1)
  have eq := sum_sdiff inc (f := lackIn F A)
  rw [sum_const,smul_eq_mul] at low
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul,mul_one] at high
  change C.card*C.card + P.card*T.card ≤ (∑ x ∈ C, lackIn F A x) + P.card*(C.card+1)
  have count := congrArg (· * C.card) (card_sdiff_add_card_eq_card inc)
  simp only [add_mul] at count
  change (C \ P).card * C.card ≤ _ at low
  rw [mul_add,mul_one]
  omega

end Erdos917
