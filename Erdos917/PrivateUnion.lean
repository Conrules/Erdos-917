import Erdos917.CoverCap

/-!
# Counting a whole independent set at a private observer

A vertex z of the large independent set sees a cover vertex x.
It misses the entire independent set as well as all the neighbors
of x in the shore, provided there are at least three. For every
other common member of these two sets, a private witness lies
outside their union. This recovers the intersection in full, up
to the observer itself.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x z : V}
    {A I D : Finset V}

theorem AnchorTriple.private_union (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) (sub : D ⊆ common3 F a b c)
    (ind : ∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y) (hz : z ∈ I ∩ D) :
    I.card + D.card ≤ lack F z + 4 := by
  obtain ⟨hi,hd⟩ := mem_inter.mp hz
  have miss : I ⊆ absent F z := fun _ hy =>
    (mem_absent F).mpr fun zy => ind _ hi _ hy (le zy)
  by_cases big : 3 ≤ D.card
  · have wide := big.trans (card_le_card sub)
    have free : ∀ x ∈ D, ∀ y ∈ D, ¬G.Adj x y :=
      fun _ hx _ hy => t.common_independent crit nar le wide (sub hx) (sub hy)
    have inc : I ∪ D ⊆ absent F z := union_subset miss fun _ hy =>
      (mem_absent F).mpr fun zy => free _ hd _ hy (le zy)
    choose p hp using fun u : ↥((I ∩ D).erase z) =>
      t.common_private crit nar le (sub hd)
        (sub (mem_inter.mp (mem_erase.mp u.property).2).2) (mem_erase.mp u.property).1
    have inj : Function.Injective p := by
      intro u v e
      exact Subtype.ext ((hp v).2.2 _ (sub (mem_inter.mp (mem_erase.mp u.property).2).2)
        (e ▸ (hp u).2.1))
    have out : univ.image p ⊆ absent F z \ (I ∪ D) := by
      intro w hw
      obtain ⟨u,_,rfl⟩ := mem_image.mp hw
      obtain ⟨ui,ud⟩ := mem_inter.mp (mem_erase.mp u.property).2
      refine mem_sdiff.mpr ⟨(mem_absent F).mpr fun e => (hp u).1 (le e),fun h => ?_⟩
      rcases mem_union.mp h with pi | pd
      · exact ind _ ui _ pi (hp u).2.1
      exact free _ ud _ pd (hp u).2.1
    have pay := (Nat.add_le_add_right (card_le_card out) _).trans_eq
      (card_sdiff_add_card_eq_card inc)
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe,card_erase_of_mem hz] at pay
    have eq := card_union_add_card_inter I D
    change I.card + D.card ≤ (absent F z).card + 4
    omega
  have low := card_le_card miss
  change I.card + D.card ≤ (absent F z).card + 4
  omega

theorem MaxStable.observer_sum (s : MaxStable G (shore F a b c) I)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G)
    (minimum : ∀ z ∈ shore F a b c, cost F 4 a ≤ cost F 4 z)
    (hx : x ∈ shore F a b c) :
    ((I.filter (F.Adj x)).card : ℝ) *
      (((shore F a b c).filter (F.Adj x)).card + (I.card : ℝ) - cost F 4 a) ≤
    extraCost F (shore F a b c) (cost F 4 a) := by
  let A := shore F a b c
  let K := I.filter (F.Adj x)
  let D := A.filter (F.Adj x)
  have bx := ((mem_shore F).mp hx).2.2
  have r : AnchorTriple F b c x := ⟨t.bc,bx.1,bx.2⟩
  have sub : D ⊆ common3 F b c x := by
    intro y hy
    obtain ⟨mem,xy⟩ := mem_filter.mp hy
    have ay := ((mem_shore F).mp mem).2.2
    exact mem_common3.mpr ⟨ay.1,ay.2,xy⟩
  have inc : K ⊆ A := fun _ hz => s.sub (mem_filter.mp hz).1
  have low (z : V) (hz : z ∈ K) : (D.card : ℝ) + I.card ≤ cost F 4 z := by
    obtain ⟨hi,xz⟩ := mem_filter.mp hz
    have eq := r.private_union crit nar le sub s.ind
      (mem_inter.mpr ⟨hi,mem_filter.mpr ⟨s.sub hi,xz⟩⟩)
    rw [Nat.add_comm] at eq
    unfold cost
    exact_mod_cast eq
  have pay : extraCost F K (cost F 4 a) ≤ extraCost F A (cost F 4 a) :=
    sum_le_sum_of_subset_of_nonneg inc fun z hz _ => sub_nonneg.mpr (minimum z hz)
  have sum := sum_le_sum (s := K) fun z hz => sub_le_sub (low z hz) (le_refl (cost F 4 a))
  rw [sum_const,nsmul_eq_mul] at sum
  exact sum.trans pay

end Erdos917
