import Erdos917.ProfileClippedPlan

/-!
# A large discount leaves fewer missing pairs on the other side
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
  {T : Finset (V × V)} {K : Finset V} {ω : V × V → ℝ} {ϕ : V → ℝ}
  {Z : V → Finset V} {L₀ : V → Prop}
  {J D₁ D₂ : Finset V} {d₀ : V → ℕ}

theorem Parts.gap_spent (s : Parts G A B C O q θ r) (sub : J ⊆ A) :
    vacancies G J B + vacancies G J C ≤ J.card*(A.card*q) := by
  rw [vacancies_hits,vacancies_hits,← sum_add_distrib]
  have each (x : V) (m : x ∈ J) :
      ((B.card:ℝ)-(hits G B x).card) + ((C.card:ℝ)-(hits G C x).card) ≤ A.card*q := by
    have e := s.row_hits (sub m)
    rw [parts_union s,Nat.cast_add] at e
    linarith only [e,s.side,s.other,Nat.cast_nonneg (α := ℝ) r]
  have eq := sum_le_sum each
  rwa [sum_const,nsmul_eq_mul] at eq

theorem ContactPlan.clip_budget (c : ContactPlan G A U R Z)
    (s : Parts G A B C O q θ r) (w : V) :
    clipSum G A B U R Z q w + vacancies G (Z w) B ≤ (Z w).card*(A.card*q) := by
  rw [c.clipSum_eq s,vacancies_hits,← sum_add_distrib]
  have each (x : V) (_ : x ∈ Z w) :
      min (rowGap G A B x q) (surplus G A U R Z w:ℝ) +
        ((B.card:ℝ)-(hits G B x).card) ≤ A.card*q := by
    apply le_trans (add_le_add_left (min_le_left _ _) _)
    unfold rowGap
    linarith only
  have eq := sum_le_sum each
  rwa [sum_const,nsmul_eq_mul] at eq

/-- The exceptional set for one column of B can be removed when
testing C. The full missing mass on A,B is kept in the inequality. -/
theorem ContactPlan.transfer (c : ContactPlan G A U R Z)
    (s : Parts G A B C O q θ r) (w : V) :
    clipSum G A B U R Z q w + vacancies G A B + vacancies G (A \ Z w) C ≤
      A.card*(A.card*q) := by
  have sub := (c w).inside
  have m := s.gap_spent (show A \ Z w ⊆ A from sdiff_subset)
  have add : ((Z w).card:ℝ)+(A \ Z w).card = A.card := by
    rw [add_comm]
    exact_mod_cast card_sdiff_add_card_eq_card sub
  have split : vacancies G (Z w) B + vacancies G (A \ Z w) B = vacancies G A B :=
    vacancies_split sub
  linarith only [m,split,c.clip_budget s w,
    congrArg (fun x : ℝ => x*(A.card*q)) add]

/-- Restrict the restored rows to any preselected subset. All missing
degrees continue to use the original parts. -/
theorem restored_restricted (G : SimpleGraph V) (A B C P Q J : Finset V) (q : ℝ)
    (sub : J ⊆ A) :
    let W := J ∩ restored G A B C P Q q
    ((J.card:ℝ)-W.card)*(A.card*q-Q.card) + vacancies G W C ≤ vacancies G J C := by
  let W := J ∩ restored G A B C P Q q
  have sw : W ⊆ J := inter_subset_left
  have low (x : V) (m : x ∈ J \ W) : rowGap G A C x q ≤ Q.card := by
    obtain ⟨xm,no⟩ := mem_sdiff.mp m
    exact le_of_not_gt fun e => no (mem_inter.mpr
      ⟨xm,restored_iff.mpr ⟨sub xm,.inr e.le⟩⟩)
  have a := discarded_cost low
  rw [card_sdiff_of_subset sw,Nat.cast_sub (card_le_card sw)] at a
  change ((J.card:ℝ)-W.card)*(A.card*q-Q.card) + vacancies G W C ≤ vacancies G J C
  linarith only [a,vacancies_split (G := G) (C := C) sw]

theorem ContactPlan.transfer_restored (c : ContactPlan G A U R Z)
    (s : Parts G A B C O q θ r) (w : V) (Q : Finset V)
    (small : (Q.card:ℝ) < A.card*q)
    (room : A.card*(A.card*q) - vacancies G A B - clipSum G A B U R Z q w ≤
      (((A \ Z w).card:ℝ)-g)*(A.card*q-Q.card)) :
    let W := (A \ Z w) ∩ restored G A B C U Q q
    g ≤ W.card ∧ g*(A.card*q)+vacancies G W C ≤ W.card*(A.card*q) := by
  have ub : vacancies G (A \ Z w) C ≤ (((A \ Z w).card:ℝ)-g)*(A.card*q-Q.card) := by
    linarith only [room,c.transfer s w]
  exact retained_mass (Nat.cast_nonneg _) small (vacancies_nonneg G _ _)
    (restored_restricted G A B C U Q (A \ Z w) q sdiff_subset) ub

end Erdos917.Profile
