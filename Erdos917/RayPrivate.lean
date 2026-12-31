import Erdos917.RayOutside

/-!
# A matching obtained from one retained spoke at each of three common neighbors
-/

namespace Erdos917.Ray
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q u a b c d : V} {i j k l : Fin 4} {f g : V → Fin 5}
    {D X Y R W H S P : Finset V}

/-- Points adjacent in G to all anchors except i, with their edge to
the chosen center k retained. -/
structure Pocket (G F : SimpleGraph V) (v : Fin 4 → V) (k i : Fin 4)
    (Y : Finset V) : Prop where
  ne : i ≠ k
  test : Usable F v k Y
  miss : ∀ y ∈ Y, ¬G.Adj (v i) y
  sees : ∀ y ∈ Y, ∀ j, j ≠ i → G.Adj (v j) y

theorem Pocket.fixed (b : Pocket G F v k i Y) (s : Star G F v k)
    (xm : x ∈ Y) (ym : y ∈ Y) (ne : y ≠ x) (h : Paint G v k x f) :
    f y = i.castSucc := by
  obtain ⟨e,o⟩ := b.test _ xm
  obtain ⟨j,jk,eq⟩ := s.palette e o h (b.test _ ym).1 ne
  by_cases ji : j = i
  · rw [← ji]; exact eq
  exact False.elim ((mem_labels.mp (mem_erase.mp
    (h.free o jk eq)).2)
      (b.sees _ ym _ ji))

theorem Pocket.stable (b : Pocket G F v k i Y) (s : Star G F v k)
    (many : 3 ≤ Y.card) (xm : x ∈ Y) (ym : y ∈ Y) : ¬G.Adj x y := by
  have t : ¬Y ⊆ ({x,y} : Finset V) := by
    intro incl
    have a := (card_le_card incl).trans
      ((card_insert_le _ _).trans (show ({y} : Finset V).card+1 ≤ 2 by simp))
    omega
  obtain ⟨z,zm,n⟩ := not_subset.mp t
  simp only [mem_insert,mem_singleton,not_or] at n
  obtain ⟨e,o⟩ := b.test z zm
  obtain ⟨f,h⟩ := s.paint e o
  intro adj
  exact h.proper.validAt ⟨(b.test _ xm).1.ne',Ne.symm n.1⟩ adj
    ((b.fixed s zm xm (Ne.symm n.1) h).trans (b.fixed s zm ym (Ne.symm n.2) h).symm)

theorem Pocket.private_neighbor (b : Pocket G F v k i Y) (s : Star G F v k)
    (xm : x ∈ Y) :
    ∃ z, G.Adj x z ∧ Outside F (v i) z ∧ ∀ y ∈ Y, G.Adj y z → y = x := by
  obtain ⟨e,o⟩ := b.test _ xm
  obtain ⟨f,h⟩ := s.paint e o
  obtain ⟨z,xz,hz⟩ := h.proper.flip.blocker s.crit.obstructed i.castSucc
  have m := h.free o b.ne hz
  have outside : Outside F (v i) z :=
    ⟨fun eq => b.miss x xm (eq ▸ xz.symm),fun a => mem_labels.mp (mem_erase.mp m).2 (s.sub a)⟩
  refine ⟨z,xz,outside,?_⟩
  intro y ym yz
  by_contra ne
  exact h.proper.validAt ⟨(b.test _ ym).1.ne',ne⟩ yz
    ((b.fixed s xm ym ne h).trans hz.symm)

theorem Pocket.family (b : Pocket G F v k i Y) (s : Star G F v k)
    (many : 3 ≤ Y.card) :
    ∃ p : Y → V, Family G F (v i) (fun y : Y => y.val) p := by
  choose p h using fun y : Y => b.private_neighbor s y.property
  refine ⟨p,Subtype.val_injective,?_,?_,fun y => (h y).1,?_,fun y => (h y).2.1⟩
  · intro a c eq
    exact Subtype.ext ((h c).2.2 _ a.property (eq ▸ (h a).1))
  · intro a c eq
    exact b.stable s many c.property a.property (eq.symm ▸ (h c).1)
  · intro y
    exact ⟨fun e => (b.test _ y.property).2 ⟨i,e.symm⟩,
      fun t => b.miss _ y.property (s.sub t)⟩

end Erdos917.Ray
