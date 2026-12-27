import Erdos917.OutsideEdges

/-!
# The crossing count for opposite sides of a rooted four-cycle
-/

namespace Erdos917.Avoiding
open Finset SimpleGraph EdgeRows Rooted
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {X Y B : Finset V} {m k : ℕ}
  {v a b : V} {δ : ℝ}

theorem anchored_rectangle (crit : EdgeCritical G 5)
    (left : Profile G B X m k) (right : Profile G B Y m k)
    (pos : 0 < δ) (fit : (m:ℝ)*(1+k) ≤ δ^2*Fintype.card V)
    (sub : X ⊆ outNbr G v) (inc : Y ⊆ outNbr G v) (dis : Disjoint X Y)
    (ha : a ∈ X) (hb : b ∈ Y) (ab : G.Adj a b) :
    count (within G X b) (within G Y a) G.Adj ≤
      2*δ*(Fintype.card V:ℝ)^2+3*B.card*(Fintype.card V:ℝ)+2*(Fintype.card V:ℝ) := by
  let U := (within G X b).erase a
  let W := (within G Y a).erase b
  have ux : U ⊆ X := (erase_subset _ _).trans (filter_subset _ _)
  have wy : W ⊆ Y := (erase_subset _ _).trans (filter_subset _ _)
  have av := ((mem_outNbr G).mp (sub ha)).symm
  have bv := ((mem_outNbr G).mp (inc hb)).symm
  have vu : v ∉ U := fun hv => ((mem_outNbr G).mp (sub (ux hv))).ne rfl
  have vw : v ∉ W := fun hv => ((mem_outNbr G).mp (inc (wy hv))).ne rfl
  have out (t : V) (h : t = a ∨ t = b ∨ t = v) :
      t ∉ (U : Set V) ∧ t ∉ (W : Set V) := by
    rcases h with rfl | rfl | rfl
    · exact ⟨notMem_erase _ _,fun ht => disjoint_left.mp dis ha (wy ht)⟩
    · exact ⟨fun ht => disjoint_left.mp dis (ux ht) hb,notMem_erase _ _⟩
    exact ⟨vu,vw⟩
  have rows (x : V) (hx : x ∈ (U : Set V)) : G.Adj b x ∧ G.Adj v x :=
    ⟨(mem_within.mp (mem_erase.mp hx).2).2,(mem_outNbr G).mp (sub (ux hx))⟩
  have cols (y : V) (hy : y ∈ (W : Set V)) : G.Adj a y ∧ G.Adj v y :=
    ⟨(mem_within.mp (mem_erase.mp hy).2).2,(mem_outNbr G).mp (inc (wy hy))⟩
  have apart : Disjoint (U : Set V) W :=
    Set.disjoint_left.mpr fun _ h k => disjoint_left.mp dis (ux h) (wy k)
  have cover (x : V) (hx : x ∈ U) (y : V) (hy : y ∈ W) (adj : G.Adj x y) :
      ∃ p q, Cert G U W p q x y :=
    crit.anchorBridge ab av bv apart out rows cols hx hy adj
  have bound := rectangle vu vw (left.mono ux) (right.mono wy) pos fit cover
  have aa : a ∈ within G X b := mem_within.mpr ⟨ha,ab.symm⟩
  have bb : b ∈ within G Y a := mem_within.mpr ⟨hb,ab⟩
  exact (count_trim G aa bb).trans (add_le_add bound le_rfl)

end Erdos917.Avoiding
