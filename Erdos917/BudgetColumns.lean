import Erdos917.BudgetDeficit

/-!
# Deficits when all deletions use the same second witness
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}
    {D Y : Finset V}
    {H : SimpleGraph V} {L R : V → V} {z : V}

/-- The same second witness may be used in every deletion.
The defining bridge only uses the graph whose missing pairs we count. -/
structure ColumnCuts (G : SimpleGraph V) (a b : V) (A D : Finset V) : Prop where
  all : ∀ y ∈ D, G.Adj b y
  cut : ∀ x ∈ A, ∀ y ∈ D, G.Adj x y →
    ∃ p, ¬ G.Adj a p ∧ Bridge (traceGraph G A D p b) x y

theorem ColumnCuts.sub (test : ColumnCuts G a b A D) (sub : Y ⊆ D) :
    ColumnCuts G a b A Y := by
  refine ⟨fun y hy => test.all _ (sub hy),?_⟩
  intro x hx y hy e
  obtain ⟨p,ap,⟨_,px,_,by',xy⟩,u,v,hx',hy',off⟩ := test.cut x hx y (sub hy) e
  refine ⟨p,ap,⟨hx,px,hy,by',xy⟩,u,v,hx',hy',?_⟩
  rintro w z ⟨wa,pw,zy,bz,wz⟩ d
  exact off ⟨wa,pw,sub zy,bz,wz⟩ d

theorem CoverSupply.column_point (l : CoverSupply G a A U S P d r i)
    (test : ColumnCuts G a b A D)
    (light : Light G A D d 1 (allowanceAt d r (A \ U).card i))
    (x : (↑S : Set V)) (y : (↑D : Set V)) (edge : across G S D x y) :
    Test (across G S D) (views G S P) (views G D {b}) x y := by
  obtain ⟨p,ap,br⟩ := test.cut _ (l.side x.property) _ y.property edge
  have qb : b ∈ ({b} : Finset V) := mem_singleton_self _
  by_cases h : Low G A p d 1 (allowanceAt d r (A \ U).card i)
  · have pp := l.cover _ ap ⟨_,x.property,br.1.2.1.symm⟩ (.inr h)
    exact .inl (restrict_bridge l.side (Subset.refl _) pp qb br)
  · have only := (guard_of_bridge br).only light y.property h
    refine .inr (.inr ⟨⟨b,qb⟩,(test.all _ y.property).symm,?_⟩)
    intro v hv ne e
    exact only _ v.property hv (fun eq => ne (Subtype.ext eq)) e

theorem CoverSupply.column_rank (l : CoverSupply G a A U S P d r i)
    (test : ColumnCuts G a b A D)
    (light : Light G A D d 1 (allowanceAt d r (A \ U).card i))
    (h : CoverMatch G A U f) (quiet : ∀ y ∈ D, ¬SeesEdge G A y) :
    (i - (A \ U).card) * (D.card - 1) + (A \ U).card * D.card ≤ holes G A D := by
  let R := (A \ U) ×ˢ D
  let pick (z : V × V) := (billed G f z.1 z.2,z.2)
  let Z := R.image pick
  let E (x : (S : Set V)) (y : (D : Set V)) := (x.val,y.val) ∈ Z
  have eq : Z.card = (A \ U).card * D.card :=
    (card_image_iff.mpr (h.bill_inj D)).trans (card_product _ _)
  have det := marked (E := E) (m := tag P S f) (n := fun _ _ => False)
    (l.column_point test light) (by
      intro x y mark
      obtain ⟨⟨p,v⟩,m,e⟩ := mem_image.mp mark
      have ev : v = y.val := congrArg Prod.snd e
      subst v
      exact .inl (l.spoke_drop h quiet x y (mem_product.mp m).1 (congrArg Prod.fst e)))
  have coe (R' : Finset V) : Fintype.card (↑R' : Set V) = R'.card := Fintype.card_coe R'
  rw [coe S,coe D,Fintype.card_coe,Fintype.card_coe,card_singleton] at det
  have info (z : V × V) (hz : z ∈ Z) : z.1 ∈ A ∧ z.2 ∈ D ∧ ¬G.Adj z.1 z.2 := by
    obtain ⟨⟨p,y⟩,mem,rfl⟩ := mem_image.mp hz
    obtain ⟨pk,yd⟩ := mem_product.mp mem
    exact ⟨(h.endpoint pk (billed_endpoint G f _ _)).1,yd,bill_missing h quiet pk yd⟩
  have raw := outside_count G l.side (Subset.refl D) Z info
  rw [← eq]
  refine (Nat.add_le_add_right (le_trans ?_ det) _).trans raw
  have ca := l.count
  exact Nat.mul_le_mul_right _ (by omega)

theorem CoverSupply.column_sum (l : CoverSupply G a A U S P 1 1 i)
    (test : ColumnCuts G a b A D) (h : CoverMatch G A U f)
    (quiet : ∀ y ∈ D, ¬SeesEdge G A y) :
    (∑ y ∈ D, (i - lackIn G A y)) ≤ i - (A \ U).card := by
  let Y := D.filter (fun y => lackIn G A y < i)
  have sub : Y ⊆ D := filter_subset _ _
  have light : Light G A Y 1 1 (allowanceAt 1 1 (A \ U).card i) := by
    intro y m
    simpa [allowanceAt] using (mem_filter.mp m).2
  have cost := spoke_arithmetic l.floor (l.column_rank (test.sub sub)
    light h (fun y hy => quiet y (sub hy)))
  have red : (∑ y ∈ Y, (i-lackIn G A y)) = ∑ y ∈ D, (i-lackIn G A y) := by
    apply sum_subset sub
    intro y m n
    have a : ¬lackIn G A y < i := fun lt => n (mem_filter.mpr ⟨m,lt⟩)
    omega
  have eq : (∑ y ∈ Y, (i-lackIn G A y)) + holes G A Y = i*Y.card := by
    rw [holes_reverse,holes,← sum_add_distrib]
    rw [sum_congr rfl (g := fun _ => i) (fun y m =>
      Nat.sub_add_cancel (le_of_lt (mem_filter.mp m).2)),sum_const,smul_eq_mul,Nat.mul_comm]
  rw [← red]
  omega

end Erdos917.Budget
