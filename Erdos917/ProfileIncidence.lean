import Erdos917.ProfileCommon

/-!
# Incidence sums in the ambient vertex type
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W P Q X Y X₀ Y₀ : Finset V} {u v x y z p : V}
  {r k h : ℕ} {q θ β δ E : ℝ}

noncomputable def hits (G : SimpleGraph V) (C : Finset V) (v : V) : Finset V :=
  C.filter fun z => G.Adj z v

theorem hits_iff : z ∈ hits G C v ↔ z ∈ C ∧ G.Adj z v := mem_filter

theorem hits_sub : hits G C v ⊆ C := filter_subset _ _

theorem hits_mono (s : B ⊆ C) : hits G B v ⊆ hits G C v :=
  fun _ h => hits_iff.mpr ⟨s (hits_iff.mp h).1,(hits_iff.mp h).2⟩

theorem near_hits (G : SimpleGraph V) (C : Finset V) (v : V) :
    (near G C v).card = (hits G C v).card := by
  apply card_bij (fun z _ => z.val)
  · exact fun z hz => hits_iff.mpr ⟨z.property,near_iff.mp hz⟩
  · exact fun _ _ _ _ e => Subtype.ext e
  · intro z hz
    obtain ⟨a,b⟩ := hits_iff.mp hz
    exact ⟨⟨z,a⟩,near_iff.mpr b,rfl⟩

theorem hits_le (G : SimpleGraph V) (C : Finset V) (v : V) :
    ((hits G C v).card:ℝ) ≤ C.card := by exact_mod_cast card_le_card hits_sub

theorem hits_twice (G : SimpleGraph V) (C : Finset V) (u v : V) :
    hits G (hits G C v) u = hits G (hits G C u) v := by
  ext z
  simp only [hits_iff,and_assoc,and_comm,and_left_comm]

noncomputable def between (G : SimpleGraph V) (B C : Finset V) : ℝ :=
  ∑ u ∈ B, ((hits G C u).card:ℝ)

theorem between_mono (s : U ⊆ B) (t : W ⊆ C) : between G U W ≤ between G B C := by
  unfold between
  apply le_trans (b := ∑ u ∈ U, ((hits G C u).card:ℝ))
  · exact sum_le_sum fun _ _ => Nat.cast_le.mpr (card_le_card (hits_mono t))
  · exact sum_le_sum_of_subset_of_nonneg s fun _ _ _ => Nat.cast_nonneg _

theorem between_empty (none : ∀ u ∈ B, ∀ v ∈ C, ¬G.Adj u v) : between G B C = 0 := by
  apply sum_eq_zero
  intro u hu
  have e : hits G C u = ∅ := eq_empty_of_forall_notMem fun v hv =>
    none u hu v (hits_iff.mp hv).1 (hits_iff.mp hv).2.symm
  rw [e,card_empty,Nat.cast_zero]

theorem vacancies_hits (G : SimpleGraph V) (B C : Finset V) :
    vacancies G B C = ∑ u ∈ B, ((C.card:ℝ)-(hits G C u).card) := by
  simp only [vacancies,near_hits]
  exact sum_finset_coe (fun u => (C.card:ℝ)-(hits G C u).card) B

theorem between_vacancies (G : SimpleGraph V) (B C : Finset V) :
    between G B C + vacancies G B C = (B.card:ℝ)*C.card := by
  rw [vacancies_hits]
  unfold between
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

theorem between_swap (G : SimpleGraph V) (B C : Finset V) :
    between G B C = between G C B := by
  linarith only [between_vacancies G B C,between_vacancies G C B,vacancies_swap G B C]

theorem vacancies_mono (s : U ⊆ B) : vacancies G U C ≤ vacancies G B C := by
  simp only [vacancies_hits]
  exact sum_le_sum_of_subset_of_nonneg s fun u _ _ => sub_nonneg.mpr (hits_le G C u)

theorem vacancies_split (s : U ⊆ B) :
    vacancies G U C + vacancies G (B \ U) C = vacancies G B C := by
  simp only [vacancies_hits]
  rw [add_comm,sum_sdiff s]

end Erdos917.Profile
