import Erdos917.RouteOmit

/-!
# Using a star disjoint from the deleted row
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*}
  {N : Y → Finset X} {Q : J → Finset Y} {U : Finset X}
  {a : X → ℝ} {t r : ℕ} {k : ℝ}
  {P : I → Finset X} {M : Y → Finset X} {m : ℕ}
  {W : I → Bool → Spokes X t}

variable [Fintype I] [Fintype Y]

theorem choose_leaves (ht : 1 ≤ t) (N : Y → Finset X) (W : I → Bool → Spokes X t) :
    ∃ pick : I → Bool → Y → Fin t, ∀ i b y, i ∉ omitAt N W y →
      leaves W i b (pick i b y) ∈ N y := by
  have hit (i : I) (b : Bool) (y : Y) :
      ∃ z, i ∉ omitAt N W y → leaves W i b z ∈ N y := by
    by_cases e : i ∈ omitAt N W y
    · exact ⟨⟨0,ht⟩,fun ne => (ne e).elim⟩
    by_contra! h
    apply e
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have missed : y ∈ blankCols N (W i b).ends univ :=
      mem_filter.mpr ⟨mem_univ _,fun z => (h z).2⟩
    unfold skipCols
    split
    · exact mem_univ _
    cases b
    · exact mem_union_right _ missed
    · exact mem_union_left _ missed
  choose pick good using hit
  exact ⟨pick,good⟩

theorem plan_pair (ht : 1 ≤ t) (N : Y → Finset X) (inside : ∀ i b, (W i b).inPart (P i)) :
    ∃ pick, Plan P N (omitAt N W) (starStart (hubs W)) (starEnd (leaves W))
      (pointTo pick) := by
  obtain ⟨pick,good⟩ := choose_leaves ht N W
  refine ⟨pick,?_⟩
  intro i x hx
  by_cases overlap : Overlap (W i true) (W i false)
  · have bad (w : Y) : i ∈ omitAt N W w :=
      mem_filter.mpr ⟨mem_univ _,by rw [skipCols,if_pos overlap]; exact mem_univ _⟩
    exact ⟨x,fun _ => False,fun _ => x,fun _ h => h.elim,
      fun w e => (e (bad w)).elim,fun _ w e => (e (bad w)).elim⟩
  have existsGood : ∃ b, ¬ (W i b).hits x := by
    by_contra! h
    exact overlap ⟨x,h true,h false⟩
  obtain ⟨b,miss⟩ := existsGood
  obtain ⟨ne,all⟩ := not_hit miss
  refine ⟨hubs W i b,fun c => c.1 = b,fun y => leaves W i b (pick i b y),?_,?_,?_⟩
  · rintro ⟨b',z⟩ use
    change b' = b at use
    subst b'
    exact ⟨(inside i b).1,ne,(inside i b).2 z,all z⟩
  · intro y ey
    exact ⟨(inside i b).2 _,all _,good i b y ey⟩
  · exact fun f w _ => star_sum (hubs W) (leaves W) pick f i b w


end Erdos917.ColumnElim
