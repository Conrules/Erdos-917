import Erdos917.BudgetColumns
import Erdos917.BudgetHall

/-!
# Vertices adjacent to a prescribed set at each column
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}
    {D Y : Finset V}
    {H : SimpleGraph V} {L R : V → V} {z : V}
    {J : V → Finset V} {w : V → Fin 5}

/-- For a pair in A by D, keep the edge to y only if the first
endpoint sees every member of J y. The other edges are unchanged. -/
def restricted (G : SimpleGraph V) (A D : Finset V) (J : V → Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x ∈ A → y ∈ D → ∀ z ∈ J y, G.Adj x z) ∧
    (y ∈ A → x ∈ D → ∀ z ∈ J x, G.Adj y z)
  symm := ⟨by intro x y h; exact ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun x e => e.1.ne rfl⟩

/-- The obstruction J y lies inside the neighborhood of a, is not
bipartite, and contains no other tested column. The tested sets may
overlap away from the columns. -/
structure Groups (G : SimpleGraph V) (a b c : V) (A D : Finset V)
    (J : V → Finset V) : Prop where
  roots : Anchors G a b c A (↑(∅ : Finset V) : Set V)
  miss : ∀ x ∈ A, ¬G.Adj a x
  ay : ∀ y ∈ D, G.Adj a y
  out : ∀ y ∈ D, y ≠ b ∧ y ≠ c
  inside : ∀ y ∈ D, ∀ z ∈ J y, G.Adj a z
  separate : ∀ y ∈ D, ∀ z ∈ J y, z ∈ D → z = y
  odd : ∀ y ∈ D, ¬TwoOn G (↑(J y) : Set V)

theorem Groups.notin (h : Groups G a b c A D J) (hx : x ∈ A) : x ∉ D :=
  fun e => h.miss _ hx (h.ay x e)

theorem Groups.center (h : Groups G a b c A D J) (x : V) :
    (restricted G A D J).Adj a x ↔ G.Adj a x := by
  have no : a ∉ A := (h.roots.outside _ (.inl rfl)).1
  have ad : a ∉ D := fun e => (h.ay a e).ne rfl
  exact ⟨fun e => e.1,fun e => ⟨e,fun m => (no m).elim,fun _ m => (ad m).elim⟩⟩

theorem Groups.row (h : Groups G a b c A D J) (hx : x ∈ A) (np : ¬G.Adj a p) :
    (restricted G A D J).Adj x p ↔ G.Adj x p :=
  ⟨fun e => e.1,fun e => ⟨e,fun _ m => (np (h.ay _ m)).elim,
    fun _ m => (h.notin hx m).elim⟩⟩

theorem Groups.matching (h : Groups G a b c A D J) (k : CoverMatch G A U f) :
    CoverMatch (restricted G A D J) A U f := by
  refine of_injection k.stable.sub (fun u hu v hv e => k.stable.ind u hu v hv e.1)
    k.mate ?_ k.inj
  intro p hp
  exact (h.row (mem_sdiff.mp hp).1 (h.miss _ (k.stable.sub (k.mate p hp)))).mpr (k.edge _ hp)

theorem Groups.supply (h : Groups G a b c A D J) (k : CoverMatch G A U f)
    (l : CoverSupply G a A U S P d r i) :
    CoverSupply (restricted G A D J) a A U S P d r i := by
  refine ⟨fun x m e => h.miss _ m e.1,(h.matching k).stable,l.sub,l.floor,l.count,?_⟩
  rintro p ap ⟨x,hx,xp⟩ test
  have no : ¬G.Adj a p := fun e => ap ((h.center _).mpr e)
  refine l.cover p no ⟨x,hx,xp.1⟩ (test.imp_right ?_)
  have eq : degreeOn (restricted G A D J) A p = degreeOn G A p :=
    congrArg Finset.card (filter_congr (fun u m => h.row m no))
  unfold Low
  rw [eq]
  exact id

end Erdos917.Budget
