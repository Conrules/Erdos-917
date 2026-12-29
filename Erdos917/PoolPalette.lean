import Erdos917.Anchors

/-!
# A pool of common neighbors can replace a single third anchor
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y a b : V} {U W : Set V}

/-- Only triples with one prescribed member from the right are tested. -/
structure Pooled (G : SimpleGraph V) (a b : V) (U W : Set V) : Prop where
  ab : G.Adj a b
  disjoint : Disjoint U W
  outside : ∀ t, t = a ∨ t = b → t ∉ U ∧ t ∉ W
  rows : ∀ u ∈ U, G.Adj b u
  cols : ∀ v ∈ W, G.Adj a v
  meet : ∀ v ∈ W, ∀ i ∈ U ∪ W, ∀ j ∈ U ∪ W, ∃ z, z ∉ U ∪ W ∧
    G.Adj a z ∧ G.Adj b z ∧ G.Adj v z ∧ G.Adj i z ∧ G.Adj j z

/-- The omitted color can depend on the particular edge deletion. -/
theorem Pooled.palette (h : Pooled G a b U W) {f : V → Fin 5}
    (crit : EdgeCritical G 5) (ok : ProperOff G x y f) (hx : x ∈ U) (hy : y ∈ W) :
    ∃ c, f a ≠ c ∧ f b ≠ c ∧ ∀ t ∈ U ∪ W, f t ≠ c := by
  have away (t : V) (ht : t = a ∨ t = b) : t ≠ x ∧ t ≠ y :=
    ⟨fun e => (h.outside t ht).1 (e.symm ▸ hx),
     fun e => (h.outside t ht).2 (e.symm ▸ hy)⟩
  have ha := away a (.inl rfl)
  have hb := away b (.inr rfl)
  have xx : x ∈ U ∪ W := Or.inl hx
  have yy : y ∈ U ∪ W := Or.inr hy
  have fresh (i) (hi : i ∈ U ∪ W) (j) (hj : j ∈ U ∪ W) :
      ∃ c, f a ≠ c ∧ f b ≠ c ∧ f y ≠ c ∧ f i ≠ c ∧ f j ≠ c := by
    obtain ⟨z,hz,az,bz,yz,iz,jz⟩ := h.meet y hy i hi j hj
    have hz' : z ≠ x ∧ z ≠ y := ⟨fun e => hz (e.symm ▸ xx),fun e => hz (e.symm ▸ yy)⟩
    exact ⟨f z,ok.validAt ha az,ok.validAt hb bz,(ok.validAt hz' yz.symm).symm,
      (ok.validAt hz' iz.symm).symm,(ok.validAt hz' jz.symm).symm⟩
  by_contra! bad
  obtain ⟨c,ac,bc,yc,_⟩ := fresh y yy y yy
  obtain ⟨i,hi,rfl⟩ := bad c ac bc
  obtain ⟨d,ad,bd,yd,id',_⟩ := fresh i hi y yy
  obtain ⟨j,hj,rfl⟩ := bad d ad bd
  obtain ⟨e,ae,be,ye,ie,je⟩ := fresh i hi j hj
  have ab := ok.validAt ha h.ab
  have ay := ok.validAt ha (h.cols y hy)
  have by' : f b ≠ f y := by
    intro eq
    exact ok.validAt hb (h.rows x hx) (eq.trans (ok.conflict crit.obstructed).symm)
  have six : ({f a,f b,f y,f i,f j,e} : Finset (Fin 5)).card = 6 := by
    simp [Finset.card_insert_of_notMem,ab,ay,ac,ad,ae,by',bc,bd,be,yc,yd,ye,id',ie,je]
  have le := Finset.card_le_univ ({f a,f b,f y,f i,f j,e} : Finset (Fin 5))
  rw [six,Fintype.card_fin] at le
  omega

end Erdos917
