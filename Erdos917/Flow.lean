import Erdos917.Sampling

/-!
# Zero flow through a bridge

A matrix supported on a bipartite graph is a circulation in each
box where its row and column sums vanish. Testing a single cut
shows that the entry on every bridge in that box is zero.
-/

namespace Erdos917
open Finset
open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y]
    {H : X → Y → Prop} {P : Set X} {Q : Set Y} {x : X} {y : Y}

/-- The cut argument does not need connectedness of the box. -/
theorem Bridge.zero_flow (h : Bridge (box H P Q) x y) (w : X → Y → ℚ)
    (rows : ∀ u, ∑ v ∈ univ.filter (· ∈ Q), w u v = 0)
    (cols : ∀ v, ∑ u ∈ univ.filter (· ∈ P), w u v = 0)
    (off : ∀ u v, ¬H u v → w u v = 0) : w x y = 0 := by
  obtain ⟨⟨hx,hy,_⟩,L,R,hl,hr,cut⟩ := h
  let A := univ.filter (· ∈ P)
  let B := univ.filter (· ∈ Q)
  let D (u : X) (v : Y) := (if L u then w u v else 0) - (if R v then w u v else 0)
  have total : ∑ u ∈ A, ∑ v ∈ B, D u v = 0 := by
    have l : ∑ u ∈ A, ∑ v ∈ B, (if L u then w u v else 0) = 0 := by
      apply sum_eq_zero
      intro u _
      by_cases hp : L u <;> simp [hp,B,rows]
    have r : ∑ u ∈ A, ∑ v ∈ B, (if R v then w u v else 0) = 0 := by
      rw [sum_comm]
      apply sum_eq_zero
      intro v _
      by_cases hq : R v <;> simp [hq,A,cols]
    simp only [D,sum_sub_distrib,l,r,sub_zero]
  have single (u : X) (hu : u ∈ A) (v : Y) (hv : v ∈ B)
      (ne : u ≠ x ∨ v ≠ y) : D u v = 0 := by
    by_cases adj : H u v
    · have eq := cut (u := u) (v := v)
        ⟨(mem_filter.mp hu).2,(mem_filter.mp hv).2,adj⟩ ne
      simp only [D,eq,sub_self]
    · simp [D,off u v adj]
  rw [sum_eq_single_of_mem x (mem_filter.mpr ⟨mem_univ _,hx⟩) (fun u hu ne =>
    sum_eq_zero fun v hv => single u hu v hv (Or.inl ne))] at total
  rw [sum_eq_single_of_mem y (mem_filter.mpr ⟨mem_univ _,hy⟩) (fun v hv ne =>
    single x (mem_filter.mpr ⟨mem_univ _,hx⟩) v hv (Or.inr ne))] at total
  simpa only [D,if_pos hl,if_neg hr,sub_zero] using total

end Erdos917
