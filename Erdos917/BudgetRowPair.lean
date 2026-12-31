import Erdos917.BudgetPrivateRow
import Erdos917.BudgetContactUnion

/-!
# Common missing neighbors forced by the endpoints of an edge
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q C : Finset V} {d r i j : ℕ} {f g : V → V}
    {X Y : Finset V}
    {z : V}

theorem private_double [Fintype V] (le : F ≤ G) (out : a ∉ C)
    (ma : ∀ t ∈ C, ¬G.Adj a t) (ind : ∀ x ∈ C, ∀ y ∈ C, ¬G.Adj x y)
    (pr : ∀ x ∈ C, ∃ p, ¬ G.Adj a p ∧ PrivateEntry G C x p)
    (hz : z ∈ C) :
    2*C.card ≤ (univ.filter fun y => ¬F.Adj a y ∧ ¬F.Adj z y).card := by
  let D := C.erase z
  choose p no one using fun u : D => pr u.val (mem_erase.mp u.property).2
  have inj : Function.Injective p := by
    intro u v eq
    apply Subtype.ext
    exact (one v).2 u.val (mem_erase.mp u.property).2 (eq ▸ (one u).1)
  let T := univ.image p
  have dis : Disjoint C T := by
    apply Finset.disjoint_left.mpr
    intro t ht m
    obtain ⟨u,_,rfl⟩ := mem_image.mp m
    exact ind u.val (mem_erase.mp u.property).2 _ ht (one u).1
  have away : a ∉ C ∪ T := by
    intro m
    rcases mem_union.mp m with na|nt
    · exact out na
    obtain ⟨u,_,eq⟩ := mem_image.mp nt
    have hit := (one u).1
    rw [eq] at hit
    exact ma _ (mem_erase.mp u.property).2 hit.symm
  have sub : insert a (C ∪ T) ⊆ univ.filter (fun y => ¬F.Adj a y ∧ ¬F.Adj z y) := by
    intro t m
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp m with rfl|m
    · exact ⟨fun e => e.ne rfl,fun e => ma z hz (le e.symm)⟩
    rcases mem_union.mp m with n|t
    · exact ⟨fun e => ma _ n (le e),fun e => ind z hz _ n (le e)⟩
    obtain ⟨u,_,rfl⟩ := mem_image.mp t
    exact ⟨fun e => no u (le e),fun e =>
      (mem_erase.mp u.property).1 ((one u).2 z hz (le e)).symm⟩
  have cap := card_le_card sub
  have eq : T.card = D.card := by
    unfold T
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]
  rw [card_insert_of_notMem away,card_union_of_disjoint dis,eq] at cap
  have sz : D.card + 1 = C.card := card_erase_add_one hz
  omega

theorem together_active (le : F ≤ G) (hx : x ∈ B) (hy : y ∈ B) (xy : G.Adj x y) :
    together F A x y ⊆ activeRows G A B := by
  intro t ht
  obtain ⟨ta,tx,ty⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨ta,x,hx,y,hy,xy,le tx,le ty⟩

theorem linked_row (an : Anchors F a b c A B) (crit : EdgeCritical G 5)
    (le : F ≤ G) (nar : Narrow G F) (stable : MaxStable G A U)
    (ma : ∀ t ∈ A, ¬G.Adj a t) (out : OuterSet G a A X)
    (hx : x ∈ B) (hy : y ∈ B) (xy : G.Adj x y) (hz : z ∈ together F A x y) :
    (together F A x y).card ≤ lackIn F (A \ U) z + lackIn F X z + 1 := by
  have inc := together_active (A := A) le hx hy xy
  refine private_row le stable ma (filter_subset _ _) out ?_ ?_ hz
  · intro u hu v hv
    obtain ⟨ua,ux,uy⟩ := mem_filter.mp hu
    obtain ⟨va,vx,vy⟩ := mem_filter.mp hv
    exact no_cross an crit le nar hx hy xy ua va (le ux) (le uy) (le vx) (le vy)
  intro t ht
  obtain ⟨p,off,hit,one⟩ := active_private an crit le nar (inc ht)
  exact ⟨p,off,hit,fun _ m => one _ (inc m)⟩

theorem linked_double [Fintype V] (an : Anchors F a b c A B) (crit : EdgeCritical G 5)
    (le : F ≤ G) (nar : Narrow G F) (ma : ∀ t ∈ A, ¬G.Adj a t)
    (hx : x ∈ B) (hy : y ∈ B) (xy : G.Adj x y) (hz : z ∈ together F A x y) :
    2*(together F A x y).card ≤ (univ.filter fun t => ¬F.Adj a t ∧ ¬F.Adj z t).card := by
  have inc := together_active (A := A) le hx hy xy
  refine private_double le (fun m => (an.outside a (.inl rfl)).1 (mem_filter.mp m).1)
    (fun _ m => ma _ (mem_filter.mp m).1) ?_ ?_ hz
  · intro u hu v hv
    obtain ⟨ua,ux,uy⟩ := mem_filter.mp hu
    obtain ⟨va,vx,vy⟩ := mem_filter.mp hv
    exact no_cross an crit le nar hx hy xy ua va (le ux) (le uy) (le vx) (le vy)
  intro t ht
  obtain ⟨p,off,hit,one⟩ := active_private an crit le nar (inc ht)
  exact ⟨p,off,hit,fun _ m => one _ (inc m)⟩

end Erdos917.Budget
