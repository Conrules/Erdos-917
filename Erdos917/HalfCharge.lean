import Erdos917.HalfArcs
import Erdos917.HalfReserve

/-!
# Two ways to charge a retained edge after paying the matching

A price of d-w applies to every arc. A price of d-w/2 can be
charged outside a bipartite graph on at most m vertices.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {A I : Finset V} {f : V → V}
    {b : V → Fin 5} {a : V → ℝ} {w d B z u : ℝ}

theorem all_arc_bound (non : ∀ x ∈ A, 0 ≤ a x)
    (deg : ∀ x ∈ A, 2*((A.filter (F.Adj x)).card : ℝ) ≤ B)
    (price : ∀ x ∈ A, ∀ y ∈ A, F.Adj x y → d ≤ a x+a y) :
    d*internalArcs F A ≤ B*(∑ x ∈ A, a x) := by
  have est := outside_arc_bound (empty_subset A) non deg
    (fun x hx y hy xy _ => price x hx y hy xy)
  have eq : internalArcs F ∅ = 0 := by rw [← internal_degree_sum,sum_empty]
  rwa [eq,sub_zero] at est

theorem CoverMatch.all_degrees (s : CoverMatch G A I f) (le : F ≤ G)
    (bound : ∀ x ∈ A \ I, 2*((A.filter (F.Adj x)).card : ℝ) ≤ B)
    (fit : 2*((A \ I).card : ℝ) ≤ B) :
    ∀ x ∈ A, 2*((A.filter (F.Adj x)).card : ℝ) ≤ B := by
  intro x hx
  by_cases hi : x ∈ I
  · have sub : A.filter (F.Adj x) ⊆ A \ I := by
      intro y hy
      obtain ⟨ha,e⟩ := mem_filter.mp hy
      exact mem_sdiff.mpr ⟨ha,fun h => s.stable.ind x hi y h (le e)⟩
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sub))
      (by norm_num : (0 : ℝ) ≤ 2)).trans fit
  exact bound x (mem_sdiff.mpr ⟨hx,hi⟩)

theorem PairWeights.shifted_arcs (p : PairWeights G F A a w d) (s : CoverMatch G A I f)
    (le : F ≤ G) (col : BinaryOn G A b) (pos : 0 ≤ w)
    (deg : ∀ x ∈ A, 2*((A.filter (F.Adj x)).card : ℝ) ≤ B)
    (choice : z = 1 ∧ u = 0 ∨ z = 1/2 ∧ u = ((A \ I).card : ℝ)^2/2)
    (hd : 0 ≤ d-z*w) (hb : 0 ≤ B) :
    (d-z*w)*(internalArcs F A-u) ≤ B*((∑ x ∈ A, a x)-(A \ I).card*w) := by
  obtain ⟨T,sub,num,e,non,cap,low,total⟩ := p.half_reserve s pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left total hb)
  rcases choice with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [sub_zero]
    apply all_arc_bound non deg
    intro x hx y hy xy
    linarith only [p.retained x hx y hy xy,cap x hx,cap y hy]
  have size : internalArcs F T ≤ ((A \ I).card : ℝ)^2/2 := by
    have lim := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _) (Nat.cast_le.mpr num) 2
    linarith only [binary_arcs_bound le col sub,lim]
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left size _) hd).trans
    (outside_arc_bound sub non deg ?_)
  intro x hx y hy xy out
  rcases not_and_or.mp out with h | h
  · linarith only [p.retained x hx y hy xy,low x hx h,cap y hy]
  linarith only [p.retained x hx y hy xy,cap x hx,low y hy h]

end Erdos917
