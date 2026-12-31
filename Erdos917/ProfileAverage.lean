import Erdos917.ProfileTails

/-!
# A complementary pair of thresholds obtained by averaging
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph ColumnElim

variable {V : Type*} {G : SimpleGraph V} {A B C O : Finset V} {x y : V}
  {f : V → Fin 5} {r k d h g : ℕ} {b : B} {a : A}
  {q θ β : ℝ} {i j : Fin 5}

/-- Pair the first term with the last, then continue inwards. -/
theorem mirrored_sum (u : ℕ → ℕ) (d l : ℕ) :
    (∑ j ∈ range l, (u (d+j)+u (d+l+(l-1-j)))) =
    ∑ j ∈ range (l+l), u (d+j) := by
  rw [sum_add_distrib,sum_range_add]
  congr 1
  simpa only [add_assoc] using sum_range_reflect (fun j => u (d+l+j)) l

theorem tail_pair_aux {u : ℕ → ℕ} (dec : Antitone u) {d l n : ℕ}
    (fit : d+(l+l) ≤ n) (hl : 0 < l) :
    ∃ h g : ℕ, d ≤ h ∧ h ≤ g ∧ h+g+1 = 2*(d+l) ∧
    d*u d+l*(u h+u g) ≤ ∑ j ∈ range n, u j := by
  let f (j : ℕ) := u (d+j)+u (d+l+(l-1-j))
  obtain ⟨j,hj,least⟩ := exists_min_image (range l) f (nonempty_range_iff.mpr hl.ne')
  have first : d*u d ≤ ∑ k ∈ range d, u k := by
    calc
      _ = ∑ _ ∈ range d, u d := by simp
      _ ≤ _ := sum_le_sum fun k hk => dec (mem_range.mp hk).le
  have second : l*f j ≤ ∑ k ∈ range (l+l), u (d+k) := by
    rw [← mirrored_sum]
    calc
      _ = ∑ _ ∈ range l, f j := by simp
      _ ≤ _ := sum_le_sum least
  have hj' := mem_range.mp hj
  refine ⟨d+j,d+l+(l-1-j),by omega,by omega,by omega,?_⟩
  have sub : range (d+(l+l)) ⊆ range n := range_mono fit
  have big := sum_le_sum_of_subset_of_nonneg (f := u) sub (fun _ _ _ => Nat.zero_le _)
  rw [sum_range_add] at big
  exact (Nat.add_le_add first second).trans big

/-- The same pair h, g controls the number of retained columns and
the possible loss of neighbors in the payment from the full part. -/
theorem tail_pair (G : SimpleGraph V) (B C : Finset V) {l : ℕ}
    (hl : 0 < l) (fit : 2*(d+l)+r ≤ C.card) :
    ∃ h g : ℕ, d ≤ h ∧ h ≤ g ∧ h+g+r < C.card ∧
    (d:ℝ)*tailSize G B C d+l*((tailSize G B C h:ℝ)+tailSize G B C g)
      ≤ vacancies G B C := by
  obtain ⟨h,g,dh,hg,t,total⟩ := tail_pair_aux (tail_antitone G B C)
    (d := d) (n := C.card) (by omega) hl
  refine ⟨h,g,dh,hg,by omega,?_⟩
  rw [← tail_sum]
  exact_mod_cast total

end Erdos917.Profile
