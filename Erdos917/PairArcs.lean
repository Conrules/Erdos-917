import Erdos917.CoverSum
import Erdos917.Unmatched

/-!
# Edges between two matched pairs

The matching sends a minimum vertex cover C into its complement I.
Two distinct edges between matched pairs must both be cross edges.
We count the matching diagonal by the same formula. The unmatched
points in I have neighbors only in C.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {A I : Finset V} {f : V → V}
    {b : V → Fin 5} {x y : V}

noncomputable def edgeEntry (F : SimpleGraph V) (x y : V) : ℝ :=
  if F.Adj x y then 1 else 0

theorem edgeEntry_sum (F : SimpleGraph V) (B : Finset V) (x : V) :
    (∑ y ∈ B, edgeEntry F x y) = ((B.filter (F.Adj x)).card : ℝ) := by
  unfold edgeEntry
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

noncomputable def pairEntry (F : SimpleGraph V) (f : V → V) (x y : V) :=
  edgeEntry F x y + edgeEntry F x (f y) + edgeEntry F y (f x)

theorem BinaryOn.no_third {z : V} (col : BinaryOn G A b)
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (xy : G.Adj x y) (yz : G.Adj y z) : ¬G.Adj x z := by
  intro xz
  exact col.proper x hx z hz xz ((col.switch hx hy hz yz).mpr
    (col.proper y hy x hx xy.symm)).symm

theorem CoverMatch.pair_entry (s : CoverMatch G A I f) (le : F ≤ G)
    (col : BinaryOn G A b) (hx : x ∈ A \ I) (hy : y ∈ A \ I) :
    pairEntry F f x y ≤ 1 ∨
      (pairEntry F f x y = 2 ∧ F.Adj x (f y) ∧ F.Adj y (f x)) := by
  have ax := (mem_sdiff.mp hx).1
  have ay := (mem_sdiff.mp hy).1
  unfold pairEntry edgeEntry
  by_cases xy : F.Adj x y
  · have u : ¬ F.Adj x (f y) := fun e => col.no_third ax ay (s.stable.sub (s.mate _ hy))
      (le xy) (s.edge _ hy) (le e)
    have v : ¬ F.Adj y (f x) := fun e => col.no_third ay ax (s.stable.sub (s.mate _ hx))
      (le xy.symm) (s.edge _ hx) (le e)
    left
    simp [xy,u,v]
  rw [if_neg xy]
  split_ifs <;> first | (left; norm_num; done) | (right; norm_num; exact ⟨by assumption,by assumption⟩)

theorem CoverMatch.pair_decomposition (s : CoverMatch G A I f) (le : F ≤ G) :
    let C := A \ I
    let U := I \ C.image f
    internalArcs F A = (∑ x ∈ C, ∑ y ∈ C, pairEntry F f x y) +
      2*(∑ x ∈ C, ∑ y ∈ U, edgeEntry F x y) := by
  let C := A \ I
  let U := I \ C.image f
  have inc : C.image f ⊆ I := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact s.mate _ hx
  have splitI (x : V) : (∑ y ∈ U, edgeEntry F x y) +
      (∑ y ∈ C, edgeEntry F x (f y)) = ∑ y ∈ I, edgeEntry F x y := by
    rw [← sum_image s.inj]
    exact sum_sdiff inc
  have splitA (x : V) : (∑ y ∈ C, edgeEntry F x y) + (∑ y ∈ I, edgeEntry F x y) =
      ∑ y ∈ A, edgeEntry F x y := sum_sdiff s.stable.sub
  have e₁ := sum_congr (s₁ := C) rfl (fun x _ => splitI x)
  have e₂ := sum_congr (s₁ := C) rfl (fun x _ => splitA x)
  rw [sum_add_distrib] at e₁ e₂
  have flip : (∑ x ∈ C, ∑ y ∈ C, edgeEntry F y (f x)) =
      ∑ x ∈ C, ∑ y ∈ C, edgeEntry F x (f y) := sum_comm
  change internalArcs F A = (∑ x ∈ C, ∑ y ∈ C, pairEntry F f x y) +
    2*(∑ x ∈ C, ∑ y ∈ U, edgeEntry F x y)
  rw [s.stable.cover_sum le]
  simp only [pairEntry,sum_add_distrib,← edgeEntry_sum]
  unfold C U at *
  linarith only [e₁,e₂,flip]

end Erdos917
