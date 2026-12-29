import Erdos917.PairSurplus

/-!
# Set aside one larger endpoint on each matching edge

Outside this set half the matching price suffices as a nominal
allowance. Subtracting the allowances leaves total positive excess
at most the unpaid balance of the matching.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {A I : Finset V} {f : V → V}
    {a : V → ℝ} {w d : ℝ}

theorem half_reserve_scalar {x y w : ℝ} (pos : 0 ≤ w) (lo : 0 ≤ y)
    (ord : y ≤ x) (pay : w ≤ x+y) :
    max (x-w) 0 + max (y-w/2) 0 ≤ x+y-w := by
  simp only [max_def]
  split_ifs <;> linarith

theorem PairWeights.half_reserve (p : PairWeights G F A a w d)
    (s : CoverMatch G A I f) (pos : 0 ≤ w) :
    ∃ T ⊆ A, T.card ≤ (A \ I).card ∧ ∃ e : V → ℝ,
      (∀ x ∈ A, 0 ≤ e x) ∧ (∀ x ∈ A, a x ≤ w+e x) ∧
      (∀ x ∈ A, x ∉ T → a x ≤ w/2+e x) ∧
      (∑ x ∈ A, e x) ≤ (∑ x ∈ A, a x)-(A \ I).card*w := by
  let C := A \ I
  let pick := fun x => if a (f x) ≤ a x then x else f x
  let T := C.image pick
  have sub : T ⊆ A := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    unfold pick
    split
    · exact (mem_sdiff.mp hx).1
    exact s.stable.sub (s.mate x hx)
  let e := fun x => max (a x - if x ∈ T then w else w/2) 0
  have small (z : V) : e z ≤ max (a z-w/2) 0 := by
    unfold e
    split
    · exact max_le_max (by linarith) le_rfl
    exact le_rfl
  have both (z : V) (hz : z ∈ T) : e z = max (a z-w) 0 := by simp [e,hz]
  refine ⟨T,sub,card_image_le,e,fun _ _ => le_max_right _ _,?_,?_,?_⟩
  · intro z _
    have h : a z - (if z ∈ T then w else w/2) ≤ e z := le_max_left _ _
    split at h <;> linarith only [h,pos]
  · intro z _ hz
    have h : a z - (if z ∈ T then w else w/2) ≤ e z := le_max_left _ _
    rw [if_neg hz] at h
    linarith only [h]
  have pair (x : V) (hx : x ∈ C) : e x+e (f x) ≤ pairSlack a f w x := by
    have mark : pick x ∈ T := mem_image_of_mem _ hx
    have ax := (mem_sdiff.mp hx).1
    have ay := s.stable.sub (s.mate x hx)
    have cost := p.original x ax _ ay (s.edge x hx)
    unfold pick at mark
    unfold pairSlack
    split at mark
    · next h =>
      rw [both x mark]
      exact (add_le_add le_rfl (small _)).trans
        (half_reserve_scalar pos (p.nonneg _ ay) h cost)
    next h =>
      rw [both _ mark,add_comm,add_comm (a x)]
      exact (add_le_add le_rfl (small _)).trans
        (half_reserve_scalar pos (p.nonneg _ ax) (le_of_not_ge h) (by rwa [add_comm]))
  have rest (z : V) (hz : z ∈ I \ C.image f) : e z ≤ a z :=
    (small _).trans (max_le (by linarith only [pos]) (p.nonneg _ (s.stable.sub (mem_sdiff.mp hz).1)))
  have sum := add_le_add (sum_le_sum pair) (sum_le_sum rest)
  rw [← s.slack_sum a w]
  have eq := s.slack_sum e 0
  simp only [pairSlack,sub_zero,mul_zero] at eq
  exact eq.symm.le.trans sum

end Erdos917
