import Erdos917.ProfileTypical
import Erdos917.ProfileDouble

/-!
# Counting the missing pairs forced by two colors
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph ColumnElim

variable {V : Type*} {G : SimpleGraph V} {A B C O : Finset V} {x y : V}
  {f : V → Fin 5} {r k : ℕ} {b : B} {a : A}
  {q θ β : ℝ} {i j : Fin 5}

/-- Missing pairs, counted once from the first shore. -/
noncomputable def vacancies (G : SimpleGraph V) (B C : Finset V) : ℝ :=
  ∑ b : B, ((C.card:ℝ) - (near G C b.val).card)

theorem vacancies_swap (G : SimpleGraph V) (B C : Finset V) :
    vacancies G B C = vacancies G C B := by
  simp only [vacancies,sum_sub_distrib,sum_const,card_univ,Fintype.card_coe,
    nsmul_eq_mul,near_reverse G C B,mul_comm (C.card:ℝ)]

/-- A whole color class within a shore. Vertices outside the neighborhood
of the deleted edge are included. -/
noncomputable def shade (B : Finset V) (f : V → Fin 5) (i : Fin 5) : Finset B :=
  univ.filter fun z => f z.val = i

theorem shade_iff {z : B} : z ∈ shade B f i ↔ f z.val = i := by simp [shade]

theorem Tints.shade_sum (t : Tints G x f r {i,j}) (B : Finset V) :
    ((near G B x).card:ℝ) ≤ (shade B f i).card + ((shade B f j).card:ℝ) + r := by
  have cover : near G B x ⊆ (shade B f i ∪ shade B f j) ∪
      ((near G B x).filter fun u => f u.val ∉ ({i,j} : Finset (Fin 5))) := by
    intro z hz
    by_cases m : f z.val ∈ ({i,j} : Finset (Fin 5))
    · exact mem_union_left _ (by simpa only [mem_union,shade_iff,mem_insert,mem_singleton] using m)
    · exact mem_union_right _ (mem_filter.mpr ⟨hz,m⟩)
  have h := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (t.rare B)))
  exact_mod_cast h

theorem View.blank (v : View G A B C r x y f) (diff : i ≠ 4)
    (D : Finset V) {z : V} (hz : f z = i) :
    ((shade D f i).card:ℝ) ≤ D.card - ((near G D z).card:ℝ) := by
  rw [le_sub_iff_add_le]
  have h : ∀ u ∈ shade D f i, ¬G.Adj u.val z := by
    intro u hu e
    exact v.no_other (by rw [v.conflict]; exact diff.symm) e hz (shade_iff.mp hu)
  exact_mod_cast avoiding_bound h

theorem View.shade_cost (v : View G A B C r x y f) (di : i ≠ 4) (dj : j ≠ 4)
    (ij : i ≠ j) :
    ((shade B f i).card:ℝ) * (shade C f i).card +
      (shade B f j).card * ((shade C f j).card:ℝ) ≤ vacancies G B C := by
  let h := fun u : B => (C.card:ℝ) - (near G C u.val).card
  have pair (l : Fin 5) (hl : l ≠ 4) :
      ((shade B f l).card:ℝ) * (shade C f l).card ≤ ∑ u ∈ shade B f l, h u := by
    have p := sum_le_sum (s := shade B f l) fun u hu => v.blank hl C (shade_iff.mp hu)
    simpa only [sum_const,nsmul_eq_mul] using p
  have dis : Disjoint (shade B f i) (shade B f j) :=
    disjoint_left.mpr fun _ u w => ij ((shade_iff.mp u).symm.trans (shade_iff.mp w))
  apply (add_le_add (pair i di) (pair j dj)).trans
  rw [← sum_union dis]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun u _ _ => sub_nonneg.mpr (near_upper G C u.val))

end Erdos917.Profile
