import Erdos917.ProfileTrace

/-!
# Constructing both kinds of bridge certificates from one deletion coloring
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph ColumnElim

variable {V : Type*} {G : SimpleGraph V} {A B C O : Finset V} {x y : V}
  {f : V → Fin 5} {r μ g : ℕ}
  {seen large : B → Prop} {b : B} {a : A}
  {E : B → Prop} {R : Finset V} {M : B → Finset A}

theorem View.certificate (c : View G A B C r a.val b.val f)
    (crit : EdgeCritical G 5) (s : Layout G A B C O r seen large)
    (adj : G.Adj a.val b.val) (hb : seen b) (ok : E b)
    (two : ∀ y : B, E y → f y.val ≠ 2)
    (list : ∀ u, G.Adj u b.val → f u = 1 → u ∈ R) :
    Certified G A B O R E b a := by
  let W : Set V := {v | ∃ y : B, v = y.val ∧ E y}
  have cols (v : V) (hv : v ∈ W) : f v ≠ 0 ∧ f v ≠ 2 := by
    obtain ⟨y,rfl,hy⟩ := hv
    exact ⟨c.avoids_zero s hb y.val (mem_union_left _ y.property),two y hy⟩
  obtain ⟨p,t,hp,ht,edge,L,Z,yes,no,agree⟩ :=
    c.proper.bridge crit.obstructed adj (U := (A : Set V)) a.property
      (W := W) ⟨b,rfl,ok⟩ (s.separate b)
      (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) c.row cols
  obtain ⟨_,pa,_,tb,_⟩ := edge
  have po : p ∈ O := by
    rcases s.cover p with h|h|h|h
    · exact False.elim (s.left p h a.val a.property pa)
    · exact False.elim (c.avoids_zero s hb p (mem_union_left _ h) hp)
    · exact False.elim (c.avoids_zero s hb p (mem_union_right _ h) hp)
    · exact h
  let i : O := ⟨p,po⟩
  let j : R := ⟨t,list t tb ht⟩
  refine ⟨i,j,fun u => L u.val,fun v => Z v.val,near_iff.mpr pa.symm,
    mem_filter.mpr ⟨near_iff.mpr tb.symm,ok⟩,near_iff.mpr adj,yes,no,?_⟩
  intro u hu v hv uv ne
  obtain ⟨vt,ev⟩ := mem_filter.mp hv
  have vu : G.Adj v.val t := near_iff.mp vt
  have up : G.Adj u.val p := near_iff.mp hu
  apply agree (u := u.val) (v := v.val)
    ⟨u.property,up.symm,⟨v,rfl,ev⟩,vu.symm,near_iff.mp uv⟩
  exact ne.imp (fun bad eq => bad (Subtype.ext eq)) (fun bad eq => bad (Subtype.ext eq))

theorem View.center_cut (c : View G A B C r a.val b.val f)
    (crit : EdgeCritical G 5) (s : Layout G A B C O r seen large)
    (adj : G.Adj a.val b.val) {z : C} (hb : seen b)
    (zmem : z ∈ adjCols G C B b) (color : f z.val = 2) :
    Certified G A B O (C ∪ O) (fun y => seen y ∧ z ∈ adjCols G C B y) b a := by
  refine c.certificate crit s adj hb ⟨hb,zmem⟩ ?_ ?_
  · intro y hy
    have zy : G.Adj z.val y.val := near_iff.mp hy.2
    exact c.no_other (by rw [c.conflict]; decide) zy.symm color
  · intro v vy hc
    rcases s.cover v with h|h|h|h
    · exact False.elim ((c.row v h).1 hc)
    · exact False.elim (s.right v h b.val b.property vy)
    · exact mem_union_left _ h
    · exact mem_union_right _ h

theorem View.large_cut (c : View G A B C r a.val b.val f)
    (crit : EdgeCritical G 5) (s : Layout G A B C O r seen large)
    (adj : G.Adj a.val b.val) (hb : seen b) (hi : large b) :
    Certified G A B O O (fun y => seen y ∧ large y) b a := by
  refine c.certificate crit s adj hb ⟨hb,hi⟩ ?_ ?_
  · exact fun y _ => c.avoids_two s hi y.val y.property
  · intro v vy hc
    rcases s.cover v with h|h|h|h
    · exact False.elim ((c.row v h).1 hc)
    · exact False.elim (s.right v h b.val b.property vy)
    · exact False.elim (c.avoids_one s hi v h hc)
    · exact h

end Erdos917.Profile
