import Erdos917.ProfileCheck

/-!
# The profile bound holds between all the checked nodes
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

variable {d k g D a b : ℕ} {L : List Ray} {l x r : ℝ}

/-- A successful finite check gives a pointwise lower bound at every
nonnegative real input, including a possible jump at the threshold. -/
theorem verify_sound (hg : 1 ≤ g) (check : verify g D d k L) (hx : 0 ≤ x) :
    (D:ℝ) ≤ (g:ℝ)*x + total d k L x := by
  let F := fun z : ℝ => (g:ℝ)*z + total d k L z
  let point := fun p : ℕ × ℕ => (p.1:ℝ)/p.2
  let T := (knots d k L).toFinset.image point
  have at_node (i j : ℕ) (p : (i,j) ∈ knots d k L) (hj : 0 < j) :
      (D:ℝ) ≤ F (point (i,j)) :=
    accept_bound hj (List.all_eq_true.mp check _ p)
  have at_zero : (D:ℝ) ≤ F 0 := by
    simpa [point] using at_node 0 1 (by simp [knots]) (by decide)
  have all_nodes (u : ℝ) (hu : u ∈ T) : (D:ℝ) ≤ F u := by
    obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hu
    rcases Nat.eq_zero_or_pos j with zero|p
    · simpa [point,zero] using at_zero
    exact at_node i j (List.mem_toFinset.mp h) p
  have tail (t : ℝ) (ht : 0 ≤ t) : t ≤ F t :=
    (le_mul_of_one_le_left ht (by exact_mod_cast hg : 1 ≤ (g:ℝ))).trans
      (le_add_of_nonneg_right (total_nonneg L d k ht))
  apply chord_cover T hx (tail x hx) at_zero all_nodes _ (tail D (by positivity))
  intro l r _ ll rr cuts
  refine chord_sum (chord_const_mul _ _ _) (total_chord _ ll rr ?_ ?_)
  · intro f hf
    have p : (f.A,f.B) ∈ knots d k L := by
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      exact List.mem_map.mpr ⟨f,hf,rfl⟩
    exact cuts _ (mem_image.mpr ⟨(f.A,f.B),List.mem_toFinset.mpr p,rfl⟩)
  · have p : (d,k) ∈ knots d k L := by simp [knots]
    exact cuts _ (mem_image.mpr ⟨(d,k),List.mem_toFinset.mpr p,rfl⟩)

end Erdos917.Profile
