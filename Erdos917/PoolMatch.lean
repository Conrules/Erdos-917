import Erdos917.PoolReserve

/-!
# Truncating costs on a matched subgraph and additional rows
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y : V}
    {A W X D U B I : Finset V} {α β d L R w t m T H p q : ℝ}

theorem pool_reserve_of_matching {f : V → V} (mat : CoverMatch G A I f)
    (size : ((A \ I).card:ℝ) = m) (sub : A ⊆ W)
    (non : ∀ x ∈ W, α ≤ cost F 4 x)
    (pair : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → w ≤ cost F 4 x-α+(cost F 4 y-α))
    (edge : ∀ z ∈ W, ∀ x ∈ W, F.Adj z x → T ≤ cost F 4 z-α+(cost F 4 x-α))
    (both : ∀ z ∈ W, ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → F.Adj z x → F.Adj z y →
      w+T ≤ cost F 4 z-α+(cost F 4 x-α)+(cost F 4 y-α))
    (root : V) : PoolReserve F W α m w T := by
  let e (r : ℝ) (x : V) := max 0 (cost F 4 x-α-r)
  have nn (r) (x) (_ : x ∈ W) : 0 ≤ e r x := le_max_left _ _
  have pay (r) (x) (hx : x ∈ A) (y) (hy : y ∈ A) (xy : G.Adj x y) :
      w-2*r ≤ e r x+e r y := by
    unfold e
    linarith only [pair x hx y hy xy,le_max_right (0:ℝ) (cost F 4 x-α-r),
      le_max_right (0:ℝ) (cost F 4 y-α-r)]
  refine ⟨non,?_,?_⟩
  · intro r _
    have h := mat.paired_neighbors (F:=F) (z:=root) (t:=0)
      (fun x hx => nn r x (sub hx)) (pay r) (fun x hx _ => nn r x (sub hx))
      (fun x hx y hy xy _ _ => by simpa using pay r x hx y hy xy) le_rfl
    rw [size,mul_zero,add_zero] at h
    exact h.trans (sum_le_sum_of_subset_of_nonneg sub (fun x hx _ => nn r x hx))
  intro z hz r nr rt low
  have one (x) (hx : x ∈ W) (zx : F.Adj z x) : T-2*r ≤ e r x :=
    le_trans (by linarith only [edge z hz x hx zx,low]) (le_max_right (0:ℝ) (cost F 4 x-α-r))
  have two (x) (hx : x ∈ A) (y) (hy : y ∈ A) (xy : G.Adj x y) (zx : F.Adj z x)
      (zy : F.Adj z y) : w-2*r+(T-2*r) ≤ e r x+e r y := by
    unfold e
    linarith only [both z hz x hx y hy xy zx zy,low,nr,
      le_max_right (0:ℝ) (cost F 4 x-α-r),le_max_right (0:ℝ) (cost F 4 y-α-r)]
  have first := mat.paired_neighbors (fun x hx => nn r x (sub hx)) (pay r)
    (fun x hx => one x (sub hx)) two (sub_nonneg.mpr rt)
  rw [size] at first
  let X := W \ A
  have last : ((X.filter (F.Adj z)).card:ℝ)*(T-2*r) ≤ ∑ x ∈ X, e r x := by
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun x hx _ => nn r x (mem_sdiff.mp hx).1))
    intro x hx
    exact one x (mem_sdiff.mp (mem_filter.mp hx).1).1 (mem_filter.mp hx).2
  have dis : Disjoint A X :=
    disjoint_left.mpr fun _ ha hx => (mem_sdiff.mp hx).2 ha
  have eq : A ∪ X = W := union_sdiff_of_subset sub
  change m*(w-2*r)+(_-m)*(T-2*r) ≤ ∑ x ∈ W, e r x
  rw [← eq,filter_union,card_union_of_disjoint
    (dis.mono (filter_subset _ _) (filter_subset _ _)),Nat.cast_add,sum_union dis]
  linarith only [first,last]

end Erdos917
