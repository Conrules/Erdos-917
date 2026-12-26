import Erdos917.Marked
import Erdos917.Holes
import Erdos917.Forced
import Erdos917.Cover

/-!
# Charging a set of missing pairs separately

Start with two independent subsets of the shores. The missing
pairs outside their product are free to charge. Inside the product,
the weighted recovery test gives additional eligible pairs.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c : V}
    {A B U W : Finset V} {f g : V → V}

/-- A blocker whose entire trace misses the other endpoint. -/
def RecoverAt (G F : SimpleGraph V) (a : V) (U : Finset V) (f : V → V) (x y : V) : Prop :=
  ∃ p, ¬F.Adj a p ∧ f p = x ∧ G.Adj x p ∧
    ∀ u ∈ U, G.Adj u p → ¬G.Adj u y

/-- Eligibility of an entry for the separate count. -/
def Charge (G F : SimpleGraph V) (a b : V) (U W : Finset V) (f g : V → V)
    (x y : V) : Prop :=
  ¬G.Adj x y ∧ (x ∈ U → y ∈ W → RecoverAt G F a U f x y ∨ RecoverAt G F b W g y x)

theorem Charge.flip {x y : V} (h : Charge G F a b U W f g x y) :
    Charge G F b a W U g f y x :=
  ⟨fun e => h.1 e.symm,fun hy hx => (h.2 hx hy).symm⟩

/-- Allow as witnesses all vertices missing the anchor in the retained graph. -/
def wideBlockers (G F : SimpleGraph V) (a : V) (U : Set V) :=
  {p | ¬F.Adj a p ∧ ∃ x ∈ U, G.Adj x p}

def wideRows (G F : SimpleGraph V) (a : V) (U : Set V) :=
  traces G (fun x : U => x.val) (fun p : wideBlockers G F a U => p.val)

def blockerMark (G F : SimpleGraph V) (a : V) (U : Set V) (f : V → V)
    (p : wideBlockers G F a U) (x : U) : Prop := x.val = f p.val

theorem RecoverAt.drop (x : (U : Set V)) (y : (W : Set V))
    (h : RecoverAt G F a U f x.val y.val) :
    CanDrop (across G U W) (wideRows G F a U) (blockerMark G F a U f) x y := by
  obtain ⟨p,no,eq,xp,off⟩ := h
  have pp : p ∈ wideBlockers G F a U := ⟨no,x.val,x.property,xp⟩
  · refine ⟨⟨p,pp⟩,xp,?_,fun u hu => off _ u.property hu⟩
    intro u _
    change u.val = f p ↔ u = x
    rw [eq,Subtype.val_injective.eq_iff]

theorem holes_card (G : SimpleGraph V) (A B : Finset V) :
    holes G A B = ((A ×ˢ B).filter (fun e => ¬G.Adj e.1 e.2)).card := by
  simp only [holes,lackIn,card_filter,sum_product]

theorem outside_count (G : SimpleGraph V) (ha : U ⊆ A) (hb : W ⊆ B)
    (T : Finset (V × V)) (off : ∀ e ∈ T, e.1 ∈ A ∧ e.2 ∈ B ∧ ¬G.Adj e.1 e.2) :
    missing (fun (x : (U : Set V)) (y : (W : Set V)) =>
      across G U W x y ∨ (x.val,y.val) ∈ T) + T.card ≤ holes G A B := by
  let L := (A ×ˢ B).filter fun e => ¬G.Adj e.1 e.2
  let H (x : (U : Set V)) (y : (W : Set V)) := across G U W x y ∨ (x.val,y.val) ∈ T
  let Z := {z : ↥(U : Set V) × ↥(W : Set V) // ¬H z.1 z.2}
  have sub : T ⊆ L := by
    intro e he
    obtain ⟨a,b,no⟩ := off e he
    exact mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,no⟩
  have incl (z : Z) : (z.val.1.val,z.val.2.val) ∈ L \ T := by
    obtain ⟨no,nt⟩ := not_or.mp z.property
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨ha z.val.1.property,hb z.val.2.property⟩,no⟩,nt⟩
  let r (z : Z) : ↥(L \ T) := ⟨_,incl z⟩
  have inj : Function.Injective r := by
    intro x y eq
    have e : (x.val.1.val,x.val.2.val) = (y.val.1.val,y.val.2.val) := congrArg Subtype.val eq
    exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst e))
      (Subtype.ext (congrArg Prod.snd e)))
  have size := Fintype.card_le_of_injective r inj
  rw [Fintype.card_coe] at size
  have eq : missing H = Fintype.card Z := by
    unfold missing Z
    rw [Fintype.card_subtype,Fintype.card_subtype]
  change missing H + T.card ≤ holes G A B
  rw [holes_card,eq]
  exact (Nat.add_le_add_right size T.card).trans_eq (card_sdiff_add_card_eq_card sub)

theorem Anchors.wide_certified (h : Anchors G a b c U W) (crit : EdgeCritical G 5)
    (le : F ≤ G) (x : (U : Set V)) (y : (W : Set V)) (adj : across G U W x y) :
    Certified (across G U W) (wideRows G F a U) (wideRows G F b W) x y := by
  obtain ⟨p,q,br⟩ := h.certified crit x y adj
  exact ⟨⟨p.val,fun e => p.property.1 (le e),p.property.2⟩,
    ⟨q.val,fun e => q.property.1 (le e),q.property.2⟩,br⟩

variable [Fintype V]

theorem wide_count (no : ∀ x ∈ U, ¬F.Adj a x)
    (ind : ∀ x ∈ U, ∀ y ∈ U, ¬G.Adj x y) :
    Fintype.card (wideBlockers G F a U) + U.card ≤ lack F a := by
  let L := univ.filter (fun y => ¬F.Adj a y)
  have size : Fintype.card (wideBlockers G F a U) ≤ (L \ U).card := by
    rw [Fintype.card_subtype]
    apply card_le_card
    intro p hp
    obtain ⟨miss,x,hx,e⟩ := (mem_filter.mp hp).2
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,miss⟩,fun hu => ind x hx p hu e⟩
  have incl : U ⊆ L := fun _ hx => mem_filter.mpr ⟨mem_univ _,no _ hx⟩
  exact (Nat.add_le_add_right size _).trans_eq (card_sdiff_add_card_eq_card incl)

/-- Any family satisfying the recovery test adds to the rank product. -/
theorem Anchors.charge_bound (h : Anchors F a b c A B) (crit : EdgeCritical G 5)
    (le : F ≤ G) (ha : U ⊆ A) (hb : W ⊆ B)
    (ua : ∀ x ∈ U, ¬F.Adj a x) (wb : ∀ y ∈ W, ¬F.Adj b y)
    (iu : ∀ x ∈ U, ∀ y ∈ U, ¬G.Adj x y)
    (iw : ∀ x ∈ W, ∀ y ∈ W, ¬G.Adj x y)
    (T : Finset (V × V))
    (ok : ∀ e ∈ T, e.1 ∈ A ∧ e.2 ∈ B ∧ Charge G F a b U W f g e.1 e.2) :
    (2 * U.card - lack F a) * (2 * W.card - lack F b) + T.card ≤ Erdos917.holes G A B := by
  let E (x : (U : Set V)) (y : (W : Set V)) := (x.val,y.val) ∈ T
  have det := marked_product (E := E)
    (m := blockerMark G F a U f) (n := blockerMark G F b W g)
    ((h.subsets le ha hb).wide_certified crit le) (by
      intro x y hxy
      rcases (ok _ hxy).2.2.2 x.property y.property with l | r
      · exact Or.inl (RecoverAt.drop x y l)
      · have rr := RecoverAt.drop y x r
        obtain ⟨j,hy,hj,off⟩ := rr
        exact Or.inr ⟨j,hy,hj,fun v hv e => off v hv (SimpleGraph.Adj.symm e)⟩)
  have raw := (Nat.mul_le_mul (probeKer.lower _ _) (probeKer.lower _ _)).trans det
  have coe (S : Finset V) : Fintype.card (↑S : Set V) = S.card := by
    rw [Fintype.card_subtype]
    exact congrArg Finset.card (by ext; simp)
  rw [coe U,coe W] at raw
  have p := wide_count ua iu
  have q := wide_count wb iw
  have count := outside_count G ha hb T fun e he =>
    ⟨(ok e he).1,(ok e he).2.1,(ok e he).2.2.1⟩
  refine le_trans (Nat.add_le_add_right (le_trans ?_ raw) _) count
  apply Nat.mul_le_mul <;> omega

end Erdos917
