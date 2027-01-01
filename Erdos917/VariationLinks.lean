import Erdos917.VariationTriangle
import Erdos917.SelectorMixed

/-!
# Counting triangles in a single conflict graph
-/

namespace Erdos917.Variation
open Finset SimpleGraph
open scoped Classical

noncomputable section

open Charge Draw Real
open Selector (Spot row link copies flagged trim mem_link trim_sub)

variable {V I : Type*} [Fintype V] {A N : V → Finset V} {R : V → V → Finset V}
  {k L H q n s v m : ℝ} {x y z : V} {t : ℕ} {f : I → V} {W : Finset V}
  {sym : ∀ x z, R x z = R z x}

def triCell (A : V → Finset V) (R : V → V → Finset V) (u x y z : V) : ℝ :=
  if y ∈ link A R u x ∧ z ∈ link A R u x ∧ z ∈ link A R u y then 1 else 0

def trianglesAt (A : V → Finset V) (R : V → V → Finset V) (u : V) : ℝ :=
  ∑ x, ∑ y, ∑ z, triCell A R u x y z

theorem triCell_nn (A : V → Finset V) (R : V → V → Finset V) (u x y z : V) :
    0 ≤ triCell A R u x y z := by
  unfold triCell
  split <;> norm_num

theorem trianglesAt_nn (A : V → Finset V) (R : V → V → Finset V) (u : V) :
    0 ≤ trianglesAt A R u :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => sum_nonneg fun z _ => triCell_nn A R u x y z

theorem trianglesAt_mono (sub : ∀ x, A x ⊆ N x) (u : V) :
    trianglesAt A R u ≤ trianglesAt N R u := by
  have inc (x : V) : link A R u x ⊆ link N R u x := by
    intro z hz
    obtain ⟨a,b,c⟩ := mem_link.mp hz
    exact mem_link.mpr ⟨sub _ a,sub _ b,c⟩
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
  rw [triCell]
  split
  next h =>
    exact le_of_eq (if_pos ⟨inc x h.1,inc x h.2.1,inc y h.2.2⟩ :
      triCell N R u x y z = 1).symm
  exact triCell_nn _ _ _ _ _ _

variable [LinearOrder I] [Fintype I]

theorem hot_link (p b c : Spot I W)
    (hit : hot (copies A sym f W) p b c) (plain : ¬(copies A sym f W).mixed p b c) :
    b.1 = c.1 ∧ triCell A R (f c.1) (row p) (row b) (row c) = 1 := by
  let F := copies A sym f W
  obtain ⟨pb,ps,bs⟩ := hit
  obtain ⟨pc,_,paid⟩ := in_seeds.mp ps
  obtain ⟨bc,eq⟩ := in_inside.mp bs
  have same : F.fee p b = F.fee p c ∧ F.fee p b = F.fee b c :=
    Classical.byContradiction fun h => plain ⟨pb,pc,bc,h⟩
  have a := flagged pb
  have b' := flagged pc
  have c' := flagged bc
  rw [same.1,paid] at a
  rw [paid] at b'
  rw [← same.2,same.1,paid] at c'
  exact ⟨eq.symm,if_pos ⟨a,b',c'⟩⟩

end

end Erdos917.Variation
