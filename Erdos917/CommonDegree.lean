import Erdos917.Triple
import Erdos917.Touch

/-!
# The cost of sharing a triangle

Fix a triangle of retained edges. For each member of its common
neighborhood, a deletion at a different member forces the other
members to take the same color. The resulting private witnesses
are disjoint from the common neighborhood once it has size three.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y z : V}

theorem AnchorTriple.common_color (t : AnchorTriple F a b c) (nar : Narrow G F)
    (le : F ≤ G) (hz : z ∈ common3 F a b c) (hx : x ∈ common3 F a b c) (xz : x ≠ z)
    {f : V → Fin 5} (hf : ProperOff G c x f)
    (hy : y ∈ common3 F a b c) (yx : y ≠ x) : f y = f z := by
  obtain ⟨az,bz,cz⟩ := mem_common3.mp hz
  obtain ⟨ax,bx,cx⟩ := mem_common3.mp hx
  obtain ⟨ay,by',cy⟩ := mem_common3.mp hy
  let v := fourAt a b c z
  have cl := fourAt_clique t az bz cz
  have centers (k) : Center F v k := cl k
  have r := frame_of_two (fun i j e => le (cl i j e)) (centers 0) (centers 1) (by decide)
  have out : x ∉ Set.range v := by
    rintro ⟨i,eq⟩
    fin_cases i
    · exact ax.ne eq
    · exact bx.ne eq
    · exact cx.ne eq
    · exact xz eq.symm
  have hits (j : Fin 4) (h : j ≠ 3) : F.Adj (v j) y := by
    fin_cases j
    · exact ay
    · exact by'
    · exact cy
    · exact (h rfl).elim
  exact r.fixed nar le (centers 2) out cx hf (i := 3) (by decide) hits yx

theorem AnchorTriple.common_private (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) (hz : z ∈ common3 F a b c)
    (hx : x ∈ common3 F a b c) (xz : x ≠ z) :
    ∃ p, ¬G.Adj z p ∧ G.Adj x p ∧ ∀ y ∈ common3 F a b c, G.Adj y p → y = x := by
  obtain ⟨f,hf⟩ := colorable_delete_iff.mp (crit.erase (le (mem_common3.mp hx).2.2))
  obtain ⟨p,xp,eq⟩ := hf.flip.blocker crit.obstructed (f z)
  refine ⟨p,fun zp => hf.validAt ⟨(mem_common3.mp hz).2.2.ne.symm,xz.symm⟩ zp eq.symm,xp,?_⟩
  intro y hy yp
  by_contra ne
  have col := t.common_color nar le hz hx xz hf hy ne
  exact hf.validAt ⟨(mem_common3.mp hy).2.2.ne.symm,ne⟩ yp (col.trans eq.symm)

theorem AnchorTriple.common_independent (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) (big : 3 ≤ (common3 F a b c).card)
    (hz : z ∈ common3 F a b c) (hy : y ∈ common3 F a b c) : ¬G.Adj z y := by
  intro zy
  obtain ⟨x,hx,xz,xy⟩ := leftover big z y
  obtain ⟨f,hf⟩ := colorable_delete_iff.mp (crit.erase (le (mem_common3.mp hx).2.2))
  have col := t.common_color nar le hz hx xz hf hy xy.symm
  exact hf.validAt ⟨(mem_common3.mp hz).2.2.ne.symm,xz.symm⟩ zy col.symm

theorem AnchorTriple.common_degree (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) (hz : z ∈ common3 F a b c) :
    2 * (common3 F a b c).card ≤ lack G z + 4 := by
  by_cases big : 3 ≤ (common3 F a b c).card
  · let A := common3 F a b c
    choose p hp using fun x : ↥(A.erase z) =>
      t.common_private crit nar le hz (mem_erase.mp x.property).2 (mem_erase.mp x.property).1
    have inj : Function.Injective p := by
      intro u v e
      exact Subtype.ext ((hp v).2.2 _ (mem_erase.mp u.property).2 (e ▸ (hp u).2.1))
    have sub : univ.image p ⊆ absent G z \ A := by
      intro w hw
      obtain ⟨x,_,rfl⟩ := mem_image.mp hw
      exact mem_sdiff.mpr ⟨(mem_absent G).mpr (hp x).1,fun h =>
        t.common_independent crit nar le big (mem_erase.mp x.property).2 h (hp x).2.1⟩
    have inc : A ⊆ absent G z := fun _ hx =>
      (mem_absent G).mpr (t.common_independent crit nar le big hz hx)
    have pay := (Nat.add_le_add_right (card_le_card sub) _).trans_eq
      (card_sdiff_add_card_eq_card inc)
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe,card_erase_of_mem hz] at pay
    unfold A at pay
    change 2*(common3 F a b c).card ≤ (absent G z).card + 4
    omega
  omega

theorem AnchorTriple.neighbor_cap (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) (hx : x ∈ shore F a b c) (hy : y ∈ shore F a b c)
    (xy : F.Adj x y) :
    2 * (((shore F a b c).filter (F.Adj x)).card : ℝ) ≤ cost F 4 y := by
  have ex := ((mem_shore F).mp hx).2.2
  have r : AnchorTriple F b c x := ⟨t.bc,ex.1,ex.2⟩
  have sub : (shore F a b c).filter (F.Adj x) ⊆ common3 F b c x := by
    intro z hz
    obtain ⟨mem,xz⟩ := mem_filter.mp hz
    have ez := ((mem_shore F).mp mem).2.2
    exact mem_common3.mpr ⟨ez.1,ez.2,xz⟩
  have bound := r.common_degree crit nar le (sub (mem_filter.mpr ⟨hy,xy⟩))
  have inc : absent G y ⊆ absent F y :=
    fun _ hw => (mem_absent F).mpr fun e => (mem_absent G).mp hw (le e)
  have less : lack G y ≤ lack F y := card_le_card inc
  have h := card_le_card sub
  unfold cost
  norm_cast
  omega

end Erdos917
