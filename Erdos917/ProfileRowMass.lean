import Erdos917.ProfileVoteCharge

/-!
# Row sums of weighted deletion events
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

noncomputable def rowMass (T : Finset (V × V)) (ω : V × V → ℝ)
    (P : V × V → Prop) (x : V) :=
  votes T ω fun e => e.1 = x ∧ P e

theorem row_mass_sum (sub : T ⊆ A ×ˢ W) (ω : V × V → ℝ) (P : V × V → Prop) :
    (∑ x ∈ A, rowMass T ω P x) = votes T ω P := by
  unfold rowMass votes
  rw [sum_comm]
  apply sum_congr rfl
  intro e em
  rw [sum_eq_single_of_mem e.1 (mem_product.mp (sub em)).1]
  · simp
  · intro x _ ne
    rw [if_neg (fun h => ne h.1.symm)]

theorem row_mass_cap (sub : T ⊆ A ×ˢ W) (pos : ∀ e ∈ T, 0 ≤ ω e)
    (P : V × V → Prop) {S : Finset V} (sa : S ⊆ A) :
    (∑ x ∈ S, rowMass T ω P x) ≤ votes T ω P := by
  rw [← row_mass_sum sub]
  exact sum_le_sum_of_subset_of_nonneg sa fun _ _ _ => votes_nonneg pos _

theorem Ballots.row_cover (b : Ballots G A W R r F T ω δ)
    {P Q L : V × V → Prop} (x : V)
    (imp : ∀ e ∈ T, e.1 = x → P e → Q e ∨ L e) :
    rowMass T ω P x ≤ rowMass T ω Q x + rowMass T ω L x := by
  apply votes_cover b.pos
  intro e m h
  exact (imp e m h.1 h.2).imp (fun q => ⟨h.1,q⟩) (fun l => ⟨h.1,l⟩)

noncomputable def heavyRows (G : SimpleGraph V) (A : Finset V)
    (F : V → V → V → Fin 5) (T : Finset (V × V)) (ω : V × V → ℝ)
    (η : ℝ) (v : V) :=
  A.filter fun x => η ≤ rowMass T ω (reversedAt G F v) x

noncomputable def columnFrequency (G : SimpleGraph V) (A : Finset V)
    (F : V → V → V → Fin 5) (T : Finset (V × V)) (ω : V × V → ℝ)
    (η : ℝ) (w v : V) : ℝ :=
  ((heavyRows G A F T ω η v ∩ hits G A w).card : ℝ)

theorem Ballots.light_cost (b : Ballots G A W R r F T ω δ)
    (η : ℝ) (v : V) :
    votes T ω (fun e => reversedAt G F v e ∧ e.1 ∉ heavyRows G A F T ω η v) ≤
      A.card*max η 0 := by
  rw [← row_mass_sum b.rectangle]
  refine le_trans (sum_le_sum (g := fun _ => max η 0) ?_) (by rw [sum_const,nsmul_eq_mul])
  intro x hx
  by_cases m : x ∈ heavyRows G A F T ω η v
  · unfold rowMass votes
    rw [sum_eq_zero]
    · exact le_max_right _ _
    intro e _
    exact if_neg (fun h => h.2.2 (h.1.symm ▸ m))
  have low : rowMass T ω (reversedAt G F v) x < η :=
    lt_of_not_ge (fun h => m (mem_filter.mpr ⟨hx,h⟩))
  exact le_trans (votes_mono b.pos (fun _ _ h => ⟨h.1,h.2.1⟩)) (low.le.trans (le_max_left _ _))

end Erdos917.Profile
