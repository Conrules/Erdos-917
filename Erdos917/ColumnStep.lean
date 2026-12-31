import Erdos917.ColumnTrim

/-!
# One more column in the rank argument
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y J D W : Type*}
  [AddCommGroup D] [Module ℚ D] [FiniteDimensional ℚ D]
  [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]

theorem rows_bound (u : X → W) (A : Finset X) :
    finrank ℚ (rows u A) ≤ A.card := by
  let g : A → W := fun x => u x.val
  have le : rows u A ≤ span ℚ (Set.range g) := by
    apply span_mono
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have h : finrank ℚ (span ℚ (Set.range g)) ≤ Fintype.card A :=
    finrank_range_le_card g
  rw [Fintype.card_coe] at h
  exact (finrank_mono le).trans h

/-- The old space already contains the common row vector at every
position of K. Only targets in rows outside K need to be added by hand. -/
theorem add_column (k : ℕ) (R A K : Finset X) (a : X → D)
    (u c : X → W) (L : D →ₗ[ℚ] W) (V : Submodule ℚ W)
    (tr : Trimmed (k+1) a R) (sub : A ⊆ R)
    (support : ∀ x ∈ R, x ∉ A → u x = 0)
    (eq : ∀ x ∈ R, u x - c x - L (a x) ∈ V)
    (known : ∀ x ∈ K, c x ∈ V) :
    ∃ Z : Submodule ℚ W, V ≤ Z ∧
      (∀ x ∈ R, c x ∈ Z ∧ u x ∈ Z) ∧
      (k+1) * finrank ℚ Z + k * (A ∩ K).card ≤
        (k+1) * finrank ℚ V + (R \ K).card + (k+1) * A.card := by
  let T := (R ∩ K) \ (A ∩ K)
  let U := V ⊔ (rows a R).map L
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
  have inc : (k+1) * finrank ℚ U + T.card ≤ (k+1) * finrank ℚ V + R.card :=
    tr.increment ts V L old
  have more : finrank ℚ Z ≤ finrank ℚ U + (A \ K).card := by
    have h := U.finrank_sup_add_finrank_inf_eq (rows u (A \ K))
    have b := rows_bound u (A \ K)
    unfold Z
    omega
  refine ⟨Z, vz, ?_, ?_⟩
  · intro x hx
    have la : L (a x) ∈ Z :=
      uz ((show (rows a R).map L ≤ U from le_sup_right)
        (mem_map_of_mem (row_mem hx)))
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
    have c3 := congrArg (fun j : ℕ => (k+1) * j) (card_sdiff_add_card_inter A K)
    have c4 := Nat.mul_le_mul_left (k+1) more
    rw [Nat.mul_add, Nat.add_mul k 1 (A ∩ K).card, one_mul] at c3
    rw [Nat.mul_add] at c4
    omega

end Erdos917.ColumnElim
