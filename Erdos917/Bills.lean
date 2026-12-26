import Erdos917.Charge
import Erdos917.Quiet

/-!
# Disjoint charges for two cover matchings

For each pair consisting of a matching edge and a vertex with
independent neighbors on that shore, select a missing pair. Use
the cover endpoint if possible. Otherwise the mate gives an
entry recoverable by the cover endpoint's witness row. The reverse
direction uses only unused vertices on the first shore.
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {A B U W : Finset V} {a b c : V}
    {f g : V → V} {x y p : V}

/-- The cover endpoint is preferred whenever it is missing. -/
noncomputable def billed (G : SimpleGraph V) (f : V → V) (p y : V) :=
  if G.Adj p y then f p else p

theorem billed_endpoint (G : SimpleGraph V) (f : V → V) (p y : V) :
    billed G f p y = p ∨ billed G f p y = f p := by
  unfold billed
  split <;> simp

theorem CoverMatch.bill (h : CoverMatch G A U f) (ma : ∀ z ∈ A, ¬F.Adj a z)
    (hp : p ∈ A \ U) (hy : y ∈ quiet G B A) :
    Charge G F a b U W f g (billed G f p y) y := by
  unfold billed
  split
  · rename_i edge
    have no (u : V) (hu : u ∈ A) (e : G.Adj u p) : ¬G.Adj u y :=
      fun uy => (mem_filter.mp hy).2 ⟨u,hu,p,(mem_sdiff.mp hp).1,e,uy.symm,edge.symm⟩
    exact ⟨no _ (h.stable.sub (h.mate _ hp)) (h.edge _ hp).symm,
      fun _ _ => Or.inl ⟨p,ma _ (mem_sdiff.mp hp).1,rfl,(h.edge _ hp).symm,
        fun u hu => no u (h.stable.sub hu)⟩⟩
  · rename_i miss
    exact ⟨miss,fun hu => ((mem_sdiff.mp hp).2 hu).elim⟩

theorem CoverMatch.bill_inj (h : CoverMatch G A U f) (T : Finset V) :
    Set.InjOn (fun z : V × V => (billed G f z.1 z.2,z.2))
      (↑((A \ U) ×ˢ T) : Set (V × V)) := by
  intro u hu v hv eq
  exact Prod.ext (h.unique_edge (mem_product.mp hu).1 (mem_product.mp hv).1
    (billed_endpoint G f _ _) (billed_endpoint G f _ _) (congrArg Prod.fst eq))
    (by have hs := congrArg Prod.snd eq; exact hs)

theorem CoverMatch.charges (h : CoverMatch G A U f) (k : CoverMatch G B W g)
    (ma : ∀ z ∈ A, ¬F.Adj a z) (mb : ∀ z ∈ B, ¬F.Adj b z) :
    ∃ T : Finset (V × V), T.card =
      (A \ U).card * (quiet G B A).card + (B \ W).card * (freeQuiet G A B U f).card ∧
      ∀ e ∈ T, e.1 ∈ A ∧ e.2 ∈ B ∧ Charge G F a b U W f g e.1 e.2 := by
  let L := (A \ U) ×ˢ quiet G B A
  let R := (B \ W) ×ˢ freeQuiet G A B U f
  let left (z : V × V) := (billed G f z.1 z.2,z.2)
  let right (z : V × V) := (z.2,billed G g z.1 z.2)
  have inj : Set.InjOn right (↑R : Set (V × V)) := by
    intro u hu v hv eq
    exact k.bill_inj _ hu hv (congrArg Prod.swap eq)
  have sep : Disjoint (L.image left) (R.image right) := by
    apply Finset.disjoint_left.mpr
    intro z hz hr
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨v,hv,eq⟩ := mem_image.mp hr
    have e : v.2 = billed G f u.1 u.2 := congrArg Prod.fst eq
    have mem : v.2 ∈ unused A U f := (mem_filter.mp (mem_product.mp hv).2).1
    exact (h.endpoint (mem_product.mp hu).1 (billed_endpoint G f u.1 u.2)).2 (e ▸ mem)
  refine ⟨L.image left ∪ R.image right,?_,?_⟩
  · rw [card_union_of_disjoint sep,card_image_iff.mpr (h.bill_inj _),
      card_image_iff.mpr inj,card_product,card_product]
  intro e he
  rcases mem_union.mp he with hL | hR
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp hL
    obtain ⟨hp,hy⟩ := mem_product.mp hu
    exact ⟨(h.endpoint hp (billed_endpoint G f _ _)).1,(mem_filter.mp hy).1,h.bill ma hp hy⟩
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp hR
    obtain ⟨hp,hx⟩ := mem_product.mp hv
    have q := h.free_subset hx
    exact ⟨(mem_filter.mp q).1,(k.endpoint hp (billed_endpoint G g _ _)).1,
      (k.bill mb hp q).flip⟩

end Erdos917
