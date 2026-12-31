import Erdos917.BudgetDeficit

/-!
# The exact deficit bound over all neighbors of a retained triangle
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}
    {D Y : Finset V}

/-- The common neighborhood of b and c contains a. Using a as the
exception in the binary coloring retains every vertex of A and D. -/
theorem common_binary (an : Anchors F a b c A D)
    (all : ∀ y ∈ D, F.Adj b y) (crit : EdgeCritical G 5)
    (le : F ≤ G) (nar : Narrow G F) :
    ∃ w, BinaryOn G (↑(A ∪ D : Finset V) : Set V) w := by
  have larger : Anchors F a b c (↑(A ∪ D : Finset V) : Set V) (↑(∅ : Finset V) : Set V) := by
    refine ⟨an.ab,an.ac,an.bc,by simp,?_,?_,?_⟩
    · intro t ht
      obtain ⟨l,r⟩ := an.outside t ht
      exact ⟨fun m => (mem_union.mp m).elim l r,by simp⟩
    · intro x hx
      rcases mem_union.mp hx with h|h
      · exact an.rows x h
      exact ⟨all _ h,(an.cols _ h).2⟩
    · intro x m
      exact (notMem_empty _ m).elim
  exact Anchors.binary (B := (∅ : Finset V)) larger crit le nar

theorem common_quiet {w : V → Fin 5}
    (binary : BinaryOn G (↑(A ∪ D : Finset V) : Set V) w) :
    ∀ y ∈ D, ¬SeesEdge G A y := by
  rintro y hy ⟨x,hx,z,hz,e,yx,yz⟩
  have a : x ∈ A ∪ D := mem_union_left _ hx
  have b : z ∈ A ∪ D := mem_union_left _ hz
  have c : y ∈ A ∪ D := mem_union_right _ hy
  obtain ⟨L,small,inside⟩ := binary.list
  exact binary.proper _ a _ b e (same_alternative small
    (inside _ c) (inside _ a) (inside _ b)
    (binary.proper _ c _ a yx) (binary.proper _ c _ b yz))

variable [Fintype V]

theorem triangle_deficit (an : Anchors F a b c A D)
    (all : ∀ y ∈ D, F.Adj b y) (crit : EdgeCritical G 5)
    (le : F ≤ G) (nar : Narrow G F) (miss : ∀ z ∈ A, ¬G.Adj a z)
    (stable : MaxStable G A U) (l : Largest G a A U 1 1 i) :
    (∑ y ∈ D, (i - lackIn G A y)) ≤ i - (A \ U).card := by
  obtain ⟨_,bin⟩ := common_binary an all crit le nar
  obtain ⟨_,pair⟩ := stable.matching
    (bin.mono (fun _ hx => mem_union_left D hx))
  exact l.toAdmissible.full_deficit (an.subsets le (Subset.refl _) (Subset.refl _))
    (fun y m => le (all y m)) crit miss pair (common_quiet bin)

theorem retained_deficit (an : Anchors F a b c A D)
    (all : ∀ y ∈ D, F.Adj b y) (crit : EdgeCritical G 5)
    (le : F ≤ G) (nar : Narrow G F) (miss : ∀ z ∈ A, ¬G.Adj a z)
    (stable : MaxStable G A U) (l : Largest G a A U 1 1 i) :
    (∑ y ∈ D, (i - lackIn F A y)) ≤ i - (A \ U).card := by
  refine (sum_le_sum ?_).trans (triangle_deficit an all crit le nar miss stable l)
  intro y _
  have mono : lackIn G A y ≤ lackIn F A y := by
    apply card_le_card
    intro x hx
    obtain ⟨m,no⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨m,fun e => no (le e)⟩
  omega

end Erdos917.Budget
