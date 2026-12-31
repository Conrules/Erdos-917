import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Checking a lower envelope between consecutive breakpoints
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

variable {l x r : ℝ}

/-- The weighted chord inequality at x between l and r. -/
def Chord (l x r : ℝ) (f : ℝ → ℝ) : Prop :=
  (r-x)*f l + (x-l)*f r ≤ (r-l)*f x

theorem chord_sum {f g : ℝ → ℝ} (a : Chord l x r f) (b : Chord l x r g) :
    Chord l x r (fun t => f t + g t) := by
  unfold Chord at *
  linarith only [a,b]

theorem chord_zero (l x r : ℝ) : Chord l x r (fun _ => 0) := by simp [Chord]

theorem chord_id (l x r : ℝ) : Chord l x r (fun t => t) := by
  unfold Chord
  exact le_of_eq (by ring)

theorem Chord.floor {f : ℝ → ℝ} (a : Chord l x r f) (ll : l ≤ x)
    (rr : x ≤ r) {d : ℝ} (u : d ≤ f l) (v : d ≤ f r) :
    d ≤ f x := by
  by_cases h : l = r
  · rwa [show x = l by linarith only [ll,rr,h]]
  have h1 := mul_le_mul_of_nonneg_left u (sub_nonneg.mpr rr)
  have h2 := mul_le_mul_of_nonneg_left v (sub_nonneg.mpr ll)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (lt_of_le_of_ne (ll.trans rr) h))
  unfold Chord at a
  linarith only [h1,h2,a]

/-- It suffices to check the ends and all internal nodes of a finite
partition, with no sorting required. -/
theorem chord_cover (T : Finset ℝ) {f : ℝ → ℝ} {d : ℝ} (hx : 0 ≤ x)
    (tail : x ≤ f x) (zero : d ≤ f 0)
    (test : ∀ u ∈ T, d ≤ f u)
    (seg : ∀ l r : ℝ, 0 ≤ l → l ≤ x → x ≤ r →
      (∀ u ∈ T, u ≤ l ∨ r ≤ u) → Chord l x r f)
    (last : d ≤ f d) : d ≤ f x := by
  by_cases hd : d ≤ x
  · exact hd.trans tail
  have top : x ≤ d := (lt_of_not_ge hd).le
  let S := insert 0 (insert d T)
  have hn : (S.filter (fun u => u ≤ x)).Nonempty :=
    ⟨0,mem_filter.mpr ⟨mem_insert_self _ _,hx⟩⟩
  have hm : (S.filter (fun u => x ≤ u)).Nonempty :=
    ⟨d,mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _),top⟩⟩
  obtain ⟨l,hl,least⟩ := exists_max_image _ id hn
  obtain ⟨r,hr,big⟩ := exists_min_image _ id hm
  have low : 0 ≤ l := least _ (mem_filter.mpr ⟨mem_insert_self _ _,hx⟩)
  have tl := mem_filter.mp hl
  have tr := mem_filter.mp hr
  have ok (u : ℝ) (hu : u ∈ S) : d ≤ f u := by
    simp only [S,mem_insert] at hu
    rcases hu with rfl|rfl|hu
    · exact zero
    · exact last
    · exact test _ hu
  apply (seg l r low tl.2 tr.2 ?_).floor tl.2 tr.2 (ok l tl.1) (ok r tr.1)
  intro u hu
  have us : u ∈ S := mem_insert_of_mem (mem_insert_of_mem hu)
  rcases le_total u x with lt|gt
  · exact Or.inl (least _ (mem_filter.mpr ⟨us,lt⟩))
  · exact Or.inr (big _ (mem_filter.mpr ⟨us,gt⟩))

end Erdos917.Profile
