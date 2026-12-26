import Erdos917.Blockers

/-!
# A pointwise bound on missing degree

Let the two sides of the observer's component have sizes `r,s`, with
the observer on the first side. The missing degree, counting the
observer itself, is at least the size of the whole vertex set under
consideration plus `r - s - 1`.
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

variable {V : Type*}

/-- Vertices in the same component on the observer's side. -/
noncomputable def sameSide (G : SimpleGraph V) (A : Finset V) (f : V → Fin 5) (x : V) :=
  (component G A x).filter fun y => f y = f x

/-- Vertices of the opposite color in this component. -/
noncomputable def otherSide (G : SimpleGraph V) (A : Finset V) (f : V → Fin 5) (x : V) :=
  (component G A x).filter fun y => ¬ f y = f x

variable {G F : SimpleGraph V} {A : Finset V} {f : V → Fin 5} {x y a : V}

theorem side_sizes (G : SimpleGraph V) (A : Finset V) (f : V → Fin 5) (x : V) :
    (sameSide G A f x).card + (otherSide G A f x).card = (component G A x).card :=
  card_filter_add_card_filter_not _

theorem BinaryOn.neighbor_other (b : BinaryOn G A f) (hx : x ∈ A)
    (hy : y ∈ A) (edge : G.Adj x y) : y ∈ otherSide G A f x :=
  mem_filter.mpr ⟨mem_component.mpr ⟨hy,.edge hx hy edge⟩,(b.proper x hx y hy edge).symm⟩

variable [Fintype V]

/-- Number of nonneighbors, counting the vertex itself. -/
noncomputable def lack (G : SimpleGraph V) (x : V) : ℕ :=
  (univ.filter fun v => ¬G.Adj x v).card

theorem lack_antitone (le : F ≤ G) (x : V) : lack G x ≤ lack F x :=
  card_le_card fun _ hy =>
    mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp hy).2 (le h)⟩

theorem lack_pos (G : SimpleGraph V) (x : V) : 0 < lack G x :=
  card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,fun e => e.ne rfl⟩⟩

/-- The blocker count, including the vertices separated by a cut. -/
theorem TwoOff.side_bound (h : TwoOff G a A) (crit : EdgeCritical G 5)
    (b : BinaryOn G A f) (hx : x ∈ A) :
    A.card + (sameSide G A f x).card ≤ lack G x + 1 + (otherSide G A f x).card := by
  let R := sameSide G A f x
  let U := otherSide G A f x
  let L := R.erase x
  have root : x ∈ R := mem_filter.mpr ⟨component_self hx,rfl⟩
  have info (z : L) : x ≠ z.val ∧ z.val ∈ A ∧ Linked G A x z.val ∧ f z.val = f x := by
    obtain ⟨ne,mem⟩ := mem_erase.mp z.property
    obtain ⟨comp,eq⟩ := mem_filter.mp mem
    exact ⟨ne.symm,(mem_component.mp comp).1,(mem_component.mp comp).2,eq⟩
  choose w hw using fun z : L => h.blocks crit x (info z).2.1
  have inj : Function.Injective w := by
    intro z v eq
    have h' : Blocks G a A x v.val (w z) := eq.symm ▸ hw v
    exact Subtype.ext ((hw z).unique h' b h.neighbors hx (info z).2.1 (info v).2.1
      (info z).1 (info v).1 (info z).2.2.2 (info v).2.2.2 (info z).2.2.1)
  let W := univ.image w
  have dis : Disjoint (A \ U) W := by
    apply Finset.disjoint_left.mpr
    intro t ht hw'
    obtain ⟨z,_,rfl⟩ := mem_image.mp hw'
    obtain ⟨mem,nmem⟩ := mem_sdiff.mp ht
    have edge := (hw z).1
    have path := (info z).2.2.1.trans (.edge (info z).2.1 mem edge)
    exact nmem (mem_filter.mpr ⟨mem_component.mpr ⟨mem,path⟩,
      fun eq => b.proper _ (info z).2.1 _ mem edge ((info z).2.2.2.trans eq.symm)⟩)
  have le : (A \ U) ∪ W ⊆ univ.filter (fun t => ¬G.Adj x t) := by
    intro t ht
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_union.mp ht with ht | ht
    · obtain ⟨mem,miss⟩ := mem_sdiff.mp ht
      exact fun e => miss (b.neighbor_other hx mem e)
    · obtain ⟨z,_,rfl⟩ := mem_image.mp ht
      exact (hw z).misses (h.neighbors x hx) (info z).1
  have count : ((A \ U) ∪ W).card ≤ lack G x := card_le_card le
  have sub : U ⊆ A := fun _ hu => (mem_component.mp (mem_filter.mp hu).1).1
  have wc : W.card = R.card - 1 := by
    unfold W
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]
    exact card_erase_of_mem root
  rw [card_union_of_disjoint dis,wc,card_sdiff_of_subset sub] at count
  change A.card + R.card ≤ lack G x + 1 + U.card
  omega

end Erdos917
