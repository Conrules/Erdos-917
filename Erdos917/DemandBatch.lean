import Erdos917.DemandRows
import Erdos917.TriangleCounts

/-!
# The degree requirements for witnesses of targets on the third shore
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {F G : SimpleGraph V} {a b c : V} {m i q : ℕ}

theorem demand_row_budget (F : SimpleGraph V) {W D : Finset V} (dis : Disjoint W D)
    (x : V) : (lackIn F D x : ℝ)+4+W.card ≤
      cost F 4 x+((W.filter (F.Adj x)).card : ℝ) := by
  have union : W.filter (fun y => ¬F.Adj x y) ∪ D.filter (fun y => ¬F.Adj x y) ⊆ absent F x := by
    intro y hy
    rcases mem_union.mp hy with h | h <;> exact (mem_absent F).mpr (mem_filter.mp h).2
  have raw := card_le_card union
  rw [card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _))] at raw
  have miss : (lackIn F W x : ℝ) + lackIn F D x ≤ (lack F x : ℝ) := by
    exact_mod_cast raw
  have eq : ((W.filter (F.Adj x)).card : ℝ) + lackIn F W x = W.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := W) (F.Adj x)
  unfold cost
  linarith only [miss,eq]

theorem AnchorTriple.merged_count (t : AnchorTriple F a b c) :
    ((shore F a b c ∪ singleView F b c a).card : ℝ) + (overlap F a b+5 : ℝ) =
      cost F 4 a := by
  have dis : Disjoint (shore F a b c) (singleView F b c a) := by
    simp only [Finset.disjoint_left,mem_shore,mem_singleView]
    tauto
  have rot : missesThree F b c a = missesThree F a b c := by
    ext p
    simp only [mem_missesThree]
    tauto
  rw [card_union_of_disjoint dis,Nat.cast_add,singleView_count,overlap_symm F c a,rot]
  linarith only [t.shore_size,t.overlap_count]

theorem ShoreData.witness_demands (s : ShoreData G F c (shore F c a b) m i q)
    (le : F ≤ G) (t : AnchorTriple F a b c) :
    let W := shore F a b c ∪ singleView F b c a
    let h := ((shore F c a b).card : ℝ)-q-m-(overlap F b c+5 : ℝ)
    let d := (m : ℝ)+(overlap F b c+5 : ℝ)-(overlap F a b+5 : ℝ)
    ∃ H ⊆ W, h ≤ H.card ∧ ∀ p ∈ H,
      h+d ≤ cost F 4 p-cost F 4 a+((W.filter (F.Adj p)).card : ℝ) := by
  intro W h d
  have dis : Disjoint W (shore F c a b) := by
    simp only [W,Finset.disjoint_left,mem_union,mem_shore,mem_singleView]
    tauto
  obtain ⟨H,sub,size,rows⟩ := s.repeat_rows le
  refine ⟨H,sub.trans subset_union_right,size,?_⟩
  intro p hp
  have eq : (W.card : ℝ)+(overlap F a b+5 : ℝ) = cost F 4 a := t.merged_count
  unfold h d
  linarith only [demand_row_budget F dis p,eq,rows p hp]

end Erdos917
