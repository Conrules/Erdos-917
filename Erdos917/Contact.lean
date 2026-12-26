import Erdos917.CommonDegree
import Erdos917.OutsideRows

/-!
# Contact with a triple common neighborhood

Only the edges at the triangle are required in the retained graph.
In particular, all vertices with a neighbor in the common set in
the original graph can be counted. This includes private witnesses
even when their unique edge to the common set has been removed.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y z : V}
    {U : Finset V}

noncomputable def contact (G : SimpleGraph V) (U : Finset V) :=
  univ.filter fun p => ∃ z ∈ U, G.Adj p z

@[simp] theorem mem_contact : y ∈ contact G U ↔ ∃ z ∈ U, G.Adj y z := by
  simp [contact]

noncomputable def reached (G F : SimpleGraph V) (a b c : V) :=
  shore F a b c ∩ contact G (common3 F a b c)

theorem reached_shore (hy : y ∈ reached G F a b c) : y ∈ shore F a b c :=
  (mem_inter.mp hy).1

theorem AnchorTriple.reached_color (t : AnchorTriple F a b c) (nar : Narrow G F) (le : F ≤ G)
    {f : V → Fin 5} (hx : x ∈ shore F a b c) (hf : ProperOff G c x f)
    (hy : y ∈ reached G F a b c) (ne : y ≠ x) : f y = f a := by
  obtain ⟨z,hz,yz⟩ := mem_contact.mp (mem_inter.mp hy).2
  obtain ⟨az,bz,cz⟩ := mem_common3.mp hz
  obtain ⟨xa,ax,bx,cx⟩ := (mem_shore F).mp hx
  obtain ⟨_,_,by',cy⟩ := (mem_shore F).mp (reached_shore hy)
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
  obtain ⟨j,nj,eq⟩ := r.palette nar le (centers 2) out cx hf cy ne
  have ok {u : V} (e : G.Adj y u) := hf.validAt ⟨cy.ne.symm,ne⟩ e
  fin_cases j
  · exact eq
  · exact (ok (le by'.symm) eq).elim
  · exact (nj rfl).elim
  · exact (ok yz eq).elim

theorem AnchorTriple.reached_private (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) (hx : x ∈ reached G F a b c) :
    ∃ p, ¬F.Adj a p ∧ G.Adj x p ∧ ∀ y ∈ reached G F a b c, G.Adj y p → y = x := by
  have mem := (mem_shore F).mp (reached_shore hx)
  obtain ⟨f,hf⟩ := colorable_delete_iff.mp (crit.erase (le mem.2.2.2))
  obtain ⟨p,xp,eq⟩ := hf.flip.blocker crit.obstructed (f a)
  refine ⟨p,fun ap => hf.validAt ⟨t.ac.ne,mem.1.symm⟩ (le ap) eq.symm,xp,?_⟩
  intro y hy yp
  by_contra ne
  have col := t.reached_color nar le (reached_shore hx) hf hy ne
  exact hf.validAt ⟨((mem_shore F).mp (reached_shore hy)).2.2.2.ne.symm,ne⟩ yp
    (col.trans eq.symm)

theorem AnchorTriple.reached_independent (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) (big : 3 ≤ (shore F a b c).card)
    (hx : x ∈ reached G F a b c) (hy : y ∈ reached G F a b c) : ¬G.Adj x y := by
  intro xy
  obtain ⟨z,hz,zx,zy⟩ := leftover big x y
  obtain ⟨f,hf⟩ := colorable_delete_iff.mp (crit.erase (le ((mem_shore F).mp hz).2.2.2))
  have col := t.reached_color nar le hz hf hx zx.symm
  have col' := t.reached_color nar le hz hf hy zy.symm
  exact hf.validAt ⟨((mem_shore F).mp (reached_shore hx)).2.2.2.ne.symm,zx.symm⟩ xy
    (col.trans col'.symm)

theorem AnchorTriple.reached_set (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) (big : 3 ≤ (shore F a b c).card) :
    WitnessSet G F a (shore F a b c) (reached G F a b c) :=
  ⟨inter_subset_left,fun _ hx _ hy => t.reached_independent crit nar le big hx hy,
    fun _ hx => t.reached_private crit nar le hx⟩

theorem AnchorTriple.contact_cost (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (nar : Narrow G F) (le : F ≤ G) (hz : z ∈ common3 F a b c) :
    (outNbr F z).card + (common3 F a b c).card ≤
      (contact G (common3 F a b c)).card + 1 := by
  let A := common3 F a b c
  choose p hp using fun x : ↥(A.erase z) =>
    t.common_private crit nar le hz (mem_erase.mp x.property).2 (mem_erase.mp x.property).1
  have inj : Function.Injective p := by
    intro u v e
    exact Subtype.ext ((hp v).2.2 _ (mem_erase.mp u.property).2 (e ▸ (hp u).2.1))
  have sub : univ.image p ⊆ contact G A \ outNbr F z := by
    intro w hw
    obtain ⟨x,_,rfl⟩ := mem_image.mp hw
    refine mem_sdiff.mpr ⟨mem_contact.mpr ⟨x,(mem_erase.mp x.property).2,(hp x).2.1.symm⟩,?_⟩
    exact fun h => (hp x).1 (le ((mem_outNbr F).mp h))
  have inc : outNbr F z ⊆ contact G A := fun _ hx =>
    mem_contact.mpr ⟨z,hz,(le ((mem_outNbr F).mp hx)).symm⟩
  have pay := (Nat.add_le_add_right (card_le_card sub) _).trans_eq
    (card_sdiff_add_card_eq_card inc)
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe,card_erase_of_mem hz] at pay
  unfold A at pay
  omega

end Erdos917
