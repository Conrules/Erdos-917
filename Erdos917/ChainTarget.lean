import Erdos917.CoupledCost

/-!
# Extra targets in a four-clique

Fix a center k. A visible singleton is a target. A visible vertex
with three missing labels and neighbors in two corresponding cells
is also a target. Both kinds have one label left. Each target forces
more colors along edges through visible two-label vertices.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y p q : V} {i j k l : Fin 4} {f : V → Fin 5} {g : Fin 4 → Fin 5}

structure ChainTarget (G F : SimpleGraph V) (v : Fin 4 → V) (k : Fin 4) (x : V) : Prop where
  out : x ∉ Set.range v
  seen : F.Adj (v k) x
  width : (labels F v x).card = 1 ∨ (labels F v x).card = 3
  free : ∃ i, labels F v x \ serves G F v x = {i}

/-- The step is directed from an already forced color to a binary
list containing that color. No choice of a reference coloring is needed. -/
inductive ChainColor (G F : SimpleGraph V) (v : Fin 4 → V) (k : Fin 4) (x : V) :
    V → Fin 4 → Prop
  | start {i : Fin 4} (h : labels F v x \ serves G F v x = {i}) : ChainColor G F v k x x i
  | step {p : V} {i : Fin 4} {q : V} {j : Fin 4} (h : ChainColor G F v k x p i) (adj : G.Adj p q)
      (seen : F.Adj (v k) q) (eq : labels F v q = {i,j}) (ne : i ≠ j) :
      ChainColor G F v k x q j

namespace ChainColor

theorem data (h : ChainColor G F v k x p i) (t : ChainTarget G F v k x) :
    F.Adj (v k) p ∧ i ∈ labels F v p ∧ (p = x ∨ (labels F v p).card = 2) := by
  cases h with
  | start free =>
    have mem := mem_sdiff.mp (show i ∈ labels F v x \ serves G F v x by rw [free]; simp)
    exact ⟨t.seen,mem.1,Or.inl rfl⟩
  | step h adj seen eq ne =>
    exact ⟨seen,by simp [eq],Or.inr (by rw [eq,card_pair ne])⟩

theorem out (h : ChainColor G F v k x p i) (t : ChainTarget G F v k x)
    (all : ∀ a, Center F v a) : p ∉ Set.range v := by
  rcases (h.data t).2.2 with rfl|two
  · exact t.out
  exact nonanchor_of_two all two.ge

theorem color (h : ChainColor G F v k x p i) (t : ChainTarget G F v k x)
    (all : ∀ a, Center F v a) (M : ListMap G F v k l f g) (kl : k ≠ l) :
    f p = g i := by
  induction h with
  | start free =>
    obtain ⟨a,mem,eq⟩ := M.list _ t.out (Or.inl t.seen)
    have e := mem_sdiff.mpr ⟨mem,M.free_color kl eq⟩
    rw [free,mem_singleton] at e
    exact e ▸ eq
  | @step p i q j h adj seen lab ne ih =>
    obtain ⟨a,mem,eq⟩ := M.list _ (nonanchor_of_two all (by rw [lab,card_pair ne])) (Or.inl seen)
    rw [lab,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl
    · exact (M.proper _ (h.out t all) _ adj (ih.trans eq.symm)).elim
    exact eq

end ChainColor

theorem FourFrame.visible_color (r : FourFrame G F v) (nar : Narrow G F) (le : F ≤ G)
    (hk : Center F v k) (t : ChainTarget G F v k y)
    (off : ProperOff G (v k) y f) (see : F.Adj (v k) p) (py : p ≠ y) :
    ∃ i ∈ labels F v p, f p = f (v i) := by
  obtain ⟨a,_,eq⟩ := r.palette nar le hk t.out t.seen off see py
  exact ⟨a,mem_labels.mpr (fun e => off.validAt ⟨see.ne.symm,py⟩ (le e.symm) eq),eq⟩

/-- When the second target is a singleton, it can remove one of the
two witnesses of a triple target. We impose the order needed below. -/
theorem ChainColor.preserved (h : ChainColor G F v k x p i)
    (r : FourFrame G F v) (nar : Narrow G F) (le : F ≤ G) (hk : Center F v k)
    (tx : ChainTarget G F v k x) (ty : ChainTarget G F v k y)
    (xy : x ≠ y) (order : (labels F v x).card ≤ (labels F v y).card)
    (off : ProperOff G (v k) y f) : f p = f (v i) := by
  induction h with
  | @start i free =>
    obtain ⟨a,mem,eq⟩ := r.visible_color nar le hk ty off tx.seen xy
    have unused : a ∉ serves G F v x := by
      intro used
      have sum := card_sdiff_add_card_eq_card (serves_subset G F v x)
      rw [free,card_singleton] at sum
      have some := card_pos.mpr ⟨a,used⟩
      obtain ⟨_,_,z,hz,zx⟩ := mem_filter.mp used
      have zy : z ≠ y := by
        intro hit
        have cell := (mem_cell.mp hz).2
        rw [hit] at cell
        rw [cell,card_singleton] at order
        omega
      have ka : k ≠ a := fun e => mem_labels.mp mem (e ▸ tx.seen)
      have fixed := r.fixed nar le hk ty.out ty.seen off ka (fun j ne => cell_sees hz ne) zy
      exact off.validAt ⟨tx.seen.ne.symm,xy⟩ zx.symm (eq.trans fixed.symm)
    have e := mem_sdiff.mpr ⟨mem,unused⟩
    rw [free,mem_singleton] at e
    exact e ▸ eq
  | @step p i q j h adj seen lab ne ih =>
    have qy : q ≠ y := by
      intro e
      have := ty.width
      rw [← e,lab,card_pair ne] at this
      omega
    obtain ⟨a,mem,eq⟩ := r.visible_color nar le hk ty off seen qy
    rw [lab,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl
    · exact (off.validAt ⟨seen.ne.symm,qy⟩ adj.symm (eq.trans ih.symm)).elim
    exact eq

end Erdos917