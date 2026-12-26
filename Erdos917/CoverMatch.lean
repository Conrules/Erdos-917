import Erdos917.Blockers
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max

/-!
# Matching a minimum vertex cover to its complement

We need a matching saturating a specified minimum cover in a
bipartite graph. Hall's condition for a subset in one color follows
by swapping it into the maximum independent set. The two colors
have disjoint neighborhoods.
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {A U : Finset V} {g : V → Fin 5}

/-- An independent set of maximum cardinality inside the given set. -/
structure MaxStable (G : SimpleGraph V) (A U : Finset V) : Prop where
  sub : U ⊆ A
  ind : ∀ x ∈ U, ∀ y ∈ U, ¬G.Adj x y
  best : ∀ T : Finset V, T ⊆ A → (∀ x ∈ T, ∀ y ∈ T, ¬G.Adj x y) → T.card ≤ U.card

private def indepSet (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, ¬G.Adj x y

theorem maxStable_exists (G : SimpleGraph V) (A : Finset V) : ∃ U, MaxStable G A U := by
  let D := A.powerset.filter (indepSet G)
  have non : D.Nonempty := ⟨∅,by simp [D,indepSet]⟩
  obtain ⟨U,hU,best⟩ := D.exists_max_image card non
  obtain ⟨sub,ind⟩ := mem_filter.mp hU
  exact ⟨U,mem_powerset.mp sub,ind,
    fun T t i => best T (mem_filter.mpr ⟨mem_powerset.mpr t,i⟩)⟩

/-- A chosen mate for each vertex outside the independent set. -/
structure CoverMatch (G : SimpleGraph V) (A U : Finset V) (f : V → V) : Prop where
  stable : MaxStable G A U
  mate : ∀ x ∈ A \ U, f x ∈ U
  edge : ∀ x ∈ A \ U, G.Adj x (f x)
  inj : Set.InjOn f (↑(A \ U) : Set V)

private theorem MaxStable.swap_bound (h : MaxStable G A U) (T : Finset V)
    (sub : T ⊆ A \ U) (ind : ∀ x ∈ T, ∀ y ∈ T, ¬G.Adj x y) :
    T.card ≤ (U.filter fun y => ∃ x ∈ T, G.Adj x y).card := by
  let R := U.filter fun y => ∃ x ∈ T, G.Adj x y
  have dis : Disjoint T (U \ R) := Finset.disjoint_left.mpr fun _ ht hu =>
    (mem_sdiff.mp (sub ht)).2 (mem_sdiff.mp hu).1
  have incl : T ∪ (U \ R) ⊆ A := union_subset (fun _ ht => (mem_sdiff.mp (sub ht)).1)
    (fun _ hu => h.sub (mem_sdiff.mp hu).1)
  have bound := h.best _ incl (by
    intro x hx y hy e
    rcases mem_union.mp hx with u | u <;> rcases mem_union.mp hy with v | v
    · exact ind x u y v e
    · exact (mem_sdiff.mp v).2 (mem_filter.mpr ⟨(mem_sdiff.mp v).1,x,u,e⟩)
    · exact (mem_sdiff.mp u).2 (mem_filter.mpr ⟨(mem_sdiff.mp u).1,y,v,e.symm⟩)
    · exact h.ind x (mem_sdiff.mp u).1 y (mem_sdiff.mp v).1 e)
  have rs : R ⊆ U := filter_subset _ _
  rw [card_union_of_disjoint dis,card_sdiff_of_subset rs] at bound
  change T.card ≤ R.card
  omega

private theorem MaxStable.hall (h : MaxStable G A U) (b : BinaryOn G A g)
    (T : Finset V) (sub : T ⊆ A \ U) :
    T.card ≤ (U.filter fun y => ∃ x ∈ T, G.Adj x y).card := by
  rcases T.eq_empty_or_nonempty with rfl | ne
  · simp
  obtain ⟨z,hz⟩ := ne
  have mem {x} (hx : x ∈ T) : x ∈ A := (mem_sdiff.mp (sub hx)).1
  let P (x : V) := g x = g z
  let L := T.filter P
  let R := T.filter (fun x => ¬P x)
  let N (W : Finset V) := U.filter fun y => ∃ x ∈ W, G.Adj x y
  have left : L.card ≤ (N L).card := by
    apply h.swap_bound _ ((filter_subset _ _).trans sub)
    intro x hx y hy e
    exact b.proper _ (mem (mem_filter.mp hx).1) _ (mem (mem_filter.mp hy).1) e
      (Eq.trans (mem_filter.mp hx).2 (Eq.symm (mem_filter.mp hy).2))
  have right : R.card ≤ (N R).card := by
    apply h.swap_bound _ ((filter_subset _ _).trans sub)
    intro x hx y hy e
    exact (mem_filter.mp hy).2 ((b.switch (mem hz) (mem (mem_filter.mp hx).1)
      (mem (mem_filter.mp hy).1) e).mpr (mem_filter.mp hx).2)
  have dis : Disjoint (N L) (N R) := by
    apply Finset.disjoint_left.mpr
    intro y hl hr
    obtain ⟨hu,x,hx,e⟩ := mem_filter.mp hl
    obtain ⟨_,w,hw,d⟩ := mem_filter.mp hr
    have eq := (b.switch (mem hz) (mem (mem_filter.mp hw).1) (h.sub hu) d).mpr
      (mem_filter.mp hw).2
    exact b.proper _ (mem (mem_filter.mp hx).1) _ (h.sub hu) e
      (Eq.trans (mem_filter.mp hx).2 eq.symm)
  have mono {D : Finset V} (sub' : D ⊆ T) : N D ⊆ N T := by
    intro y hy
    obtain ⟨hu,x,hx,e⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hu,x,sub' hx,e⟩
  have l : L ⊆ T := filter_subset _ _
  have r : R ⊆ T := filter_subset _ _
  have size : L.card + R.card = T.card := card_filter_add_card_filter_not P
  exact size.ge.trans ((Nat.add_le_add left right).trans
    ((card_union_of_disjoint dis).ge.trans (card_le_card (union_subset (mono l) (mono r)))))

theorem MaxStable.matching (h : MaxStable G A U) (b : BinaryOn G A g) :
    ∃ f, CoverMatch G A U f := by
  let C := A \ U
  let t (x : C) := U.filter (G.Adj x.val)
  have hall (s : Finset C) : s.card ≤ (s.biUnion t).card := by
    let T := s.image Subtype.val
    have sub : T ⊆ C := by
      intro u hu
      obtain ⟨x,_,rfl⟩ := mem_image.mp hu
      exact x.property
    have eq : T.card = s.card := card_image_of_injective _ Subtype.val_injective
    rw [← eq]
    refine (h.hall b T sub).trans (card_le_card ?_)
    intro y hy
    obtain ⟨hu,x,hx,e⟩ := mem_filter.mp hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hu,e⟩⟩
  obtain ⟨f,inj,ok⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let m (x : V) := if hx : x ∈ C then f ⟨x,hx⟩ else x
  refine ⟨m,h,?_,?_,?_⟩
  · intro x hx
    rw [show m x = f ⟨x,hx⟩ from dif_pos hx]
    exact (mem_filter.mp (ok ⟨x,hx⟩)).1
  · intro x hx
    rw [show m x = f ⟨x,hx⟩ from dif_pos hx]
    exact (mem_filter.mp (ok ⟨x,hx⟩)).2
  · intro x hx y hy eq
    rw [show m x = f ⟨x,hx⟩ from dif_pos hx,show m y = f ⟨y,hy⟩ from dif_pos hy] at eq
    exact congrArg Subtype.val (inj eq)

end Erdos917
