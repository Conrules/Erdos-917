import Erdos917.PoolPalette

/-!
# Bridge certificates without a fixed common anchor
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {U W : Set V} {a b : V}

theorem Pooled.certified (h : Pooled G a b U W) (crit : EdgeCritical G 5)
    (x : U) (y : W) (hxy : across G U W x y) :
    Certified (across G U W) (blockerRows G a U) (blockerRows G b W) x y := by
  have edge : G.Adj x.val y.val := hxy
  obtain ⟨g,hg⟩ := colorable_delete_iff.mp (crit.erase edge)
  have ok (t : V) (ht : t = a ∨ t = b) : t ≠ x.val ∧ t ≠ y.val :=
    ⟨fun e => (h.outside t ht).1 (e.symm ▸ x.property),
     fun e => (h.outside t ht).2 (e.symm ▸ y.property)⟩
  have ha := ok a (.inl rfl)
  have hb := ok b (.inr rfl)
  obtain ⟨c,ac,bc,miss⟩ := h.palette crit hg x.property y.property
  have hyU : y.val ∉ U := fun h' => Set.disjoint_left.mp h.disjoint h' y.property
  obtain ⟨p,q,hp,hq,br⟩ := hg.bridge crit.obstructed edge x.property y.property hyU
    (hg.validAt ha h.ab) ac bc
    (fun u hu => ⟨(hg.validAt hb (h.rows u hu)).symm,miss u (.inl hu)⟩)
    (fun v hv => ⟨(hg.validAt ha (h.cols v hv)).symm,miss v (.inr hv)⟩)
  obtain ⟨⟨_,hpx,_,hqy,_⟩,L,R,hl,hr,cut⟩ := br
  have pp : p ∈ blockers G a U :=
    ⟨fun e => hg.validAt ha e hp.symm,x.val,x.property,hpx.symm⟩
  have qq : q ∈ blockers G b W :=
    ⟨fun e => hg.validAt hb e hq.symm,y.val,y.property,hqy.symm⟩
  refine ⟨⟨p,pp⟩,⟨q,qq⟩,⟨hpx.symm,hqy.symm,edge⟩,fun u => L u.val,
    fun v => R v.val,hl,hr,?_⟩
  intro u v huv hne
  have pu : G.Adj u.val p := huv.1
  have qv : G.Adj v.val q := huv.2.1
  apply cut ⟨u.property,pu.symm,v.property,qv.symm,huv.2.2⟩
  exact hne.imp (fun ne he => ne (Subtype.ext he)) (fun ne he => ne (Subtype.ext he))

end Erdos917
