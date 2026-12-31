import Erdos917.RayOutside

/-!
# Four-clique estimates from matching edges outside a center
-/

namespace Erdos917.Ray
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q u a b c d : V} {i j k l : Fin 4} {f g : V → Fin 5}
    {D X Y R W H S P : Finset V}

variable [Fintype V] {ι : Type*} [Fintype ι] {L M : ι → V}

theorem Star.matched (s : Star G F v k)
    (ed : F.Adj (v k) u) (out : u ∉ Set.range v) (b : Family G F (v k) L M)
    (left : ∀ j, G.Adj (L j) u) (right : ∀ j, G.Adj (M j) u) :
    2*Fintype.card V + Fintype.card ι ≤
      2*lack F (v k) + (∑ i ∈ univ.erase k, lack G (v i)) + 5 := by
  obtain ⟨f,h⟩ := s.paint ed out
  have t := b.cover (exterior F v k f)
    (fun i => s.cover h ed (b.left i) (b.right i) (b.edge i) (left i) (right i))
  exact le_trans (Nat.add_le_add_left t _) (s.cost h ed out)

theorem Star.match_miss (s : Star G F v k)
    (ed : F.Adj (v k) u) (out : u ∉ Set.range v) (b : Family G F (v k) L M) :
    2*Fintype.card V + Fintype.card ι ≤
      2*lack F (v k) + (∑ i ∈ univ.erase k, lack G (v i)) + 5 +
        (commonMiss G F (v k) u).card := by
  obtain ⟨f,h⟩ := s.paint ed out
  have t := b.cover (exterior F v k f ∪ commonMiss G F (v k) u)
    (fun i => s.cover_miss h ed (b.left i) (b.right i) (b.edge i))
  have low := t.trans (card_union_le _ _)
  have high := s.cost h ed out
  omega

omit [Fintype V] in
/-- Even an arbitrary triangle of G inside one retained neighborhood
is sufficient. -/
theorem star_of_triangle (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G)
    (ab : F.Adj a b) (ax : F.Adj a x) (ay : F.Adj a y)
    (bx : G.Adj b x) (by' : G.Adj b y) (xy : G.Adj x y) :
    Star G F (fourAt a b x y) 0 := by
  refine ⟨crit,nar,le,fourAt_clique ⟨le ab,le ax,bx⟩ (le ay) by' xy,?_⟩
  intro j ne
  fin_cases j
  · exact (ne rfl).elim
  · exact ab
  · exact ax
  · exact ay

theorem other_lacks (G : SimpleGraph V) (a b x y : V) :
    (∑ i ∈ univ.erase (0 : Fin 4), lack G (fourAt a b x y i)) =
      lack G b + lack G x + lack G y := by
  have eq := sum_erase_add (f := fun i => lack G (fourAt a b x y i)) univ (mem_univ (0 : Fin 4))
  rw [Fin.sum_univ_four] at eq
  change (∑ i ∈ univ.erase (0 : Fin 4), lack G (fourAt a b x y i)) + lack G a =
    lack G a + lack G b + lack G x + lack G y at eq
  omega

theorem triangle_cost (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G)
    (ab : F.Adj a b) (ax : F.Adj a x) (ay : F.Adj a y)
    (bx : G.Adj b x) (by' : G.Adj b y) (xy : G.Adj x y) :
    2*Fintype.card V ≤ 2*lack F a + (lack G b + lack G x + lack G y) + 5 := by
  have t := (star_of_triangle crit nar le ab ax ay bx by' xy).base
  rw [other_lacks] at t
  exact t

end Erdos917.Ray
