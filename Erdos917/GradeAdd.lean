import Erdos917.GradeStep

/-!
# Reusing row vectors and previously revealed bands
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y J D W : Type*}
  [AddCommGroup D] [Module ℚ D] [FiniteDimensional ℚ D]
  [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
  {l t : ℕ} {a : X → D} {S R N : Finset X}

theorem Rate.add (tr : Rate l t a S R) (le : t ≤ l) (A K : Finset X)
    (u c : X → W) (L : D →ₗ[ℚ] W) (V : Submodule ℚ W)
    (sub : A ⊆ R) (support : ∀ x ∈ R, x ∉ A → u x = 0)
    (eq : ∀ x ∈ R, u x - c x - L (a x) ∈ V)
    (known : ∀ x ∈ K, c x ∈ V)
    (past : ∀ x ∈ S, L (a x) ∈ V) :
    ∃ Z : Submodule ℚ W, V ≤ Z ∧
      (∀ x ∈ R, c x ∈ Z ∧ u x ∈ Z) ∧
      l * finrank ℚ Z ≤ l * finrank ℚ V +
        t * (R \ K).card + t * A.card + (l-t) * (A \ K).card := by
  let T := (R ∩ K) \ (A ∩ K)
  let U := V ⊔ (rows a (S ∪ R)).map L
  let Z := U ⊔ rows u (A \ K)
  have vu : V ≤ U := le_sup_left
  have uz : U ≤ Z := le_sup_left
  have vz := vu.trans uz
  have old : ∀ x ∈ T, L (a x) ∈ V := by
    intro x hx
    obtain ⟨h, notin⟩ := mem_sdiff.mp hx
    obtain ⟨hr, hk⟩ := mem_inter.mp h
    have zero := support x hr fun ha => notin (mem_inter.mpr ⟨ha, hk⟩)
    have hh := eq x hr
    rw [zero] at hh
    simpa only [sub_sub_cancel] using V.sub_mem (V.sub_mem V.zero_mem (known x hk)) hh
  have ts : T ⊆ R := by
    intro x hx
    exact (mem_inter.mp (mem_sdiff.mp hx).1).1
  have inc : l * finrank ℚ U + t * T.card ≤ l * finrank ℚ V + t * R.card :=
    tr.increment ts V L (fun x hx => (mem_union.mp hx).elim (past x) (old x))
  have more : finrank ℚ Z ≤ finrank ℚ U + (A \ K).card := by
    have h := U.finrank_sup_add_finrank_inf_eq (rows u (A \ K))
    have b := rows_bound u (A \ K)
    unfold Z
    omega
  refine ⟨Z, vz, ?_, ?_⟩
  · intro x hx
    have la : L (a x) ∈ Z :=
      uz ((show (rows a (S ∪ R)).map L ≤ U from le_sup_right)
        (mem_map_of_mem (row_mem (mem_union_right _ hx))))
    have both : u x - c x ∈ Z := by
      simpa only [sub_add_cancel] using Z.add_mem (vz (eq x hx)) la
    by_cases hk : x ∈ K
    · have cx := vz (known x hk)
      exact ⟨cx, by simpa only [sub_add_cancel] using Z.add_mem both cx⟩
    · have ux : u x ∈ Z := by
        by_cases ha : x ∈ A
        · exact (show rows u (A \ K) ≤ Z from le_sup_right)
            (row_mem (mem_sdiff.mpr ⟨ha, hk⟩))
        · rw [support x hx ha]
          exact Z.zero_mem
      exact ⟨by simpa only [sub_sub_cancel] using Z.sub_mem ux both, ux⟩
  · have s : A ∩ K ⊆ R ∩ K := by
      intro x hx
      exact mem_inter.mpr ⟨sub (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
    have c1 : T.card + (A ∩ K).card = (R ∩ K).card :=
      card_sdiff_add_card_eq_card s
    have c2 := card_sdiff_add_card_inter R K
    have c3 := card_sdiff_add_card_inter A K
    have sum : R.card + (A \ K).card = T.card + (R \ K).card + A.card := by omega
    have e := congrArg (fun n : ℕ => t * n) sum
    simp only [Nat.mul_add] at e
    have c4 := Nat.mul_le_mul_left l more
    have diff := Nat.mul_le_mul_right (A \ K).card le
    rw [Nat.mul_add] at c4
    rw [Nat.sub_mul]
    omega


end Erdos917.ColumnElim
