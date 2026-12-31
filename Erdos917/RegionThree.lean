import Erdos917.RegionBalance

/-!
# A three-colorable set obtained by deleting at most c vertices
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}

theorem two_plus_one (free : FreePart G A) (two : Binary G B) (sep : ∀ u ∈ B, u ∉ A) :
    Three G (A ∪ B) := by
  obtain ⟨f,ok⟩ := two
  let g (x : V) : Fin 3 := if x ∈ A then 2 else (f x).castSucc
  have a (x : V) (m : x ∈ A) : g x = 2 := if_pos m
  have b (x : V) (m : x ∈ B) : g x = (f x).castSucc := if_neg (sep x m)
  have diff (x : V) : (f x).castSucc ≠ (2 : Fin 3) :=
    (show ∀ z : Fin 2, z.castSucc ≠ (2 : Fin 3) by decide) (f x)
  refine ⟨g,?_⟩
  intro x mx y my xy
  rcases mem_union.mp mx with xm|xm <;> rcases mem_union.mp my with ym|ym
  · exact (free _ xm _ ym xy).elim
  · rw [a _ xm,b _ ym]
    exact (diff _).symm
  · rw [b _ xm,a _ ym]
    exact diff _
  · rw [b _ xm,b _ ym]
    exact fun eq => ok x xm y ym xy (Fin.ext (congrArg (@Fin.val 3) eq))

theorem Cut.three (h : Cut G U A T L r b d) (s : Scale U.card b c d) :
    Three G (A ∪ steady G T b c) :=
  two_plus_one (h.independent s) (h.binary s)
    (fun _ m => h.separate (mem_steady.mp m).1)

/-- Every edge of G inside the remaining vertex set is respected. -/
theorem Zone.trim (h : Zone G U L r b d) (s : Scale U.card b c d) :
    ∃ S ⊆ U, U.card ≤ S.card+c ∧ Three G S := by
  by_cases n : U.Nonempty
  · obtain ⟨A,p⟩ := largest_exists G U d
    let T := U \ A
    have q : Cut G U A T L r b d := ⟨h,n,p,rfl⟩
    have st := steady_sub G T b c
    refine ⟨_,union_subset q.row (st.trans q.rest),?_,q.three s⟩
    have sep : Disjoint A (steady G T b c) :=
      disjoint_left.mpr fun _ a b => q.separate (st b) a
    rw [card_union_of_disjoint sep]
    have := q.total
    have := s.trim G (card_le_card q.rest)
    omega
  · refine ⟨U,Subset.refl _,by omega,fun _ => 0,?_⟩
    intro x m
    exact (n ⟨x,m⟩).elim

end Erdos917.Region
