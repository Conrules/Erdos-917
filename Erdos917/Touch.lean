import Erdos917.Triple

/-!
# A shore and the triple common neighborhood

For each vertex of a shore which sees the triple common neighborhood
we may use a different fourth anchor. The forced color is nevertheless
the same for every such vertex.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y z : V}

noncomputable def touching (F : SimpleGraph V) (a b c : V) :=
  (shore F a b c).filter fun y => ∃ z ∈ common3 F a b c, F.Adj y z

theorem touch_shore (hy : y ∈ touching F a b c) : y ∈ shore F a b c :=
  (mem_filter.mp hy).1

theorem AnchorTriple.touch_color (t : AnchorTriple F a b c) (nar : Narrow G F) (le : F ≤ G)
    {f : V → Fin 5} (hx : x ∈ shore F a b c) (hf : ProperOff G c x f)
    (hy : y ∈ touching F a b c) (ne : y ≠ x) : f y = f a := by
  obtain ⟨z,hz,yz⟩ := (mem_filter.mp hy).2
  obtain ⟨az,bz,cz⟩ := mem_common3.mp hz
  obtain ⟨xa,ax,bx,cx⟩ := (mem_shore F).mp hx
  obtain ⟨_,_,by',cy⟩ := (mem_shore F).mp (touch_shore hy)
  have cl := fourAt_clique t az bz cz
  let v := fourAt a b c z
  have centers (k) : Center F v k := cl k
  have r := frame_of_two (fun i j e => le (cl i j e)) (centers 0) (centers 1) (by decide)
  have out : x ∉ Set.range v := by
    rintro ⟨i,eq⟩
    have zx : z ≠ x := fun e => ax (e ▸ az)
    fin_cases i
    · exact xa eq.symm
    · exact bx.ne eq
    · exact cx.ne eq
    · exact zx eq
  have hits (j : Fin 4) (h : j ≠ 0) : F.Adj (v j) y := by
    fin_cases j
    · exact (h rfl).elim
    · exact by'
    · exact cy
    · exact yz.symm
  exact r.fixed nar le (centers 2) out cx hf (i := 0) (by decide) hits ne

theorem AnchorTriple.touch_private (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) (hx : x ∈ touching F a b c) :
    ∃ p, ¬F.Adj a p ∧ G.Adj x p ∧ ∀ y ∈ touching F a b c, G.Adj y p → y = x := by
  have mem := (mem_shore F).mp (touch_shore hx)
  obtain ⟨f,hf⟩ := colorable_delete_iff.mp (crit.erase (le mem.2.2.2))
  obtain ⟨p,xp,eq⟩ := hf.flip.blocker crit.obstructed (f a)
  refine ⟨p,fun ap => hf.validAt ⟨t.ac.ne,mem.1.symm⟩ (le ap) eq.symm,xp,?_⟩
  intro y hy yp
  by_contra ne
  have col := t.touch_color nar le (touch_shore hx) hf hy ne
  exact hf.validAt ⟨((mem_shore F).mp (touch_shore hy)).2.2.2.ne.symm,ne⟩ yp
    (col.trans eq.symm)

theorem AnchorTriple.touch_independent (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) (big : 3 ≤ (shore F a b c).card)
    (hx : x ∈ touching F a b c) (hy : y ∈ touching F a b c) : ¬G.Adj x y := by
  intro xy
  obtain ⟨z,hz,zx,zy⟩ := leftover big x y
  obtain ⟨f,hf⟩ := colorable_delete_iff.mp (crit.erase (le ((mem_shore F).mp hz).2.2.2))
  have col := t.touch_color nar le hz hf hx zx.symm
  have col' := t.touch_color nar le hz hf hy zy.symm
  exact hf.validAt ⟨((mem_shore F).mp (touch_shore hx)).2.2.2.ne.symm,zx.symm⟩ xy
    (col.trans col'.symm)

theorem AnchorTriple.touch_bound (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) :
    2 * (touching F a b c).card ≤ lack F a + 4 := by
  by_cases big : 3 ≤ (shore F a b c).card
  · let A := touching F a b c
    choose p hp using fun x : A => t.touch_private crit nar le x.property
    have inj : Function.Injective p := by
      intro u v e
      exact Subtype.ext ((hp v).2.2 _ u.property (e ▸ (hp u).2.1))
    have sub : univ.image p ⊆ absent F a \ A := by
      intro z hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      exact mem_sdiff.mpr ⟨(mem_absent F).mpr (hp x).1,fun h =>
        t.touch_independent crit nar le big x.property h (hp x).2.1⟩
    have inc : A ⊆ absent F a := fun _ hx =>
      (mem_absent F).mpr ((mem_shore F).mp (touch_shore hx)).2.1
    have pay := (Nat.add_le_add_right (card_le_card sub) _).trans_eq
      (card_sdiff_add_card_eq_card inc)
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at pay
    change 2*A.card ≤ (absent F a).card + 4
    omega
  have small : (touching F a b c).card ≤ (shore F a b c).card := card_le_card (filter_subset _ _)
  omega

end Erdos917
