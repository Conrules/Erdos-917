import Erdos917.ProfileFringe
import Erdos917.ProfileMinority

/-!
# A reversed color class has few neighbors beyond the other one
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d α μ : ℕ} {q θ β δ E τ η : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}
  {Ω : ℝ} {κ ν : ℕ}
  {D H X₁ Y₁ : Finset V} {i j : Fin 5} {M m l t g : ℝ}

theorem View.weakly_separated (v : View G A D H r x y f) (s : Parts G A B C O q θ r)
    (ax : x ∈ A) (t : Tints G x f r {i,j}) (di : i ≠ 4) :
    SparseTo G (group C f i) (B \ group B f j) (A.card*q) := by
  intro z zm
  have zi := (group_eq.mp zm).2
  by_contra! high
  have few : (hits G (B \ group B f j) z ∩ hits G B x).card ≤ r := by
    have small := t.rare B
    rw [← offPair_card] at small
    refine le_trans (card_le_card ?_) small
    intro u m
    obtain ⟨uz,ux⟩ := mem_inter.mp m
    obtain ⟨ub,ne⟩ := mem_sdiff.mp (hits_sub uz)
    refine mem_filter.mpr ⟨ub,(hits_iff.mp ux).2,?_⟩
    intro h
    rcases mem_insert.mp h with hi|hj
    · exact v.no_other (by rw [v.conflict]; exact di.symm) (hits_iff.mp uz).2 zi hi
    · exact ne (group_eq.mpr ⟨ub,mem_singleton.mp hj⟩)
  exact not_lt.mpr few (s.hit_many ax (hits_sub.trans sdiff_subset) high)

theorem tints_exchange (t : Tints G x f r {i,j}) : Tints G x f r {j,i} := by
  rw [show ({j,i} : Finset (Fin 5)) = {i,j} by ext; simp [or_comm]]
  exact t

theorem Parts.shade_budget (s : Parts G A B C O q θ r) (crit : EdgeCritical G 5)
    (ax : x ∈ A) (yt : y ∈ B ∪ C) (c : Dye G x y r f)
    (di : i ≠ 4) (dj : j ≠ 4) (ij : i ≠ j) :
    (group B f i).card*((group C f i).card:ℝ) +
      (group B f j).card*((group C f j).card:ℝ) ≤ vacancies G B C := by
  simp only [← shade_group]
  rcases mem_union.mp yt with yb|yc
  · exact (s.in_view crit ax yb c).shade_cost di dj ij
  · rw [vacancies_swap,mul_comm,mul_comm ((shade B f j).card:ℝ)]
    exact (s.flip.in_view crit ax yc c).shade_cost di dj ij

theorem Parts.shade_degree (s : Parts G A B C O q θ r) (crit : EdgeCritical G 5)
    (ax : x ∈ A) (yt : y ∈ B ∪ C) (c : Dye G x y r f)
    (t : Tints G x f r {i,j}) (di : i ≠ 4) :
    SparseTo G (group C f i) (B \ group B f j) (A.card*q) := by
  rcases mem_union.mp yt with yb|yc
  · exact (s.in_view crit ax yb c).weakly_separated s ax t di
  · exact (s.flip.in_view crit ax yc c).weakly_separated s ax t di

end Erdos917.Profile
