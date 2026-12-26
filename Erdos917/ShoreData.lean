import Erdos917.OutsideRows

/-!
# Numerical data on a single shore

In addition to the size m of a smallest vertex cover, retain the
number q of vertices outside a largest set of independent targets
with private witnesses. We allow the target count to be raised
to m. The intermediate value b is the sum of m and the rank term.
Shore sizes zero, one and two are covered by the same inequalities.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a : V} {A I : Finset V}
    {m b q : ℕ}

structure ShoreData (G F : SimpleGraph V) (a : V) (A : Finset V) (m b q : ℕ) : Prop where
  cover : m ≤ b
  rank : b ≤ q
  size : q + m ≤ A.card
  lower : 2*A.card ≤ m + b + (lack F a + 4)
  reports : ∃ U, MaxStable G A U ∧ m ≤ (A \ U).card ∧
    b - m ≤ 2*U.card - lack F a
  targets : ∀ T : Finset V, T ⊆ A → (3 ≤ A.card → WitnessSet G F a A T) →
    T.card + q ≤ A.card
  outside : (A.card - q)*(A.card - q) ≤ holes F A (absent F a \ A) +
    m*(A.card - q) + 2*A.card
  exactCover : 3 ≤ A.card → ∃ I, MaxStable G A I ∧ (A \ I).card = m
  realized : 3 ≤ A.card → m < A.card - q →
    ∃ T, WitnessSet G F a A T ∧ T.card = A.card - q

omit [Fintype V] in
theorem largest_targets (G F : SimpleGraph V) (a : V) (A : Finset V) :
    ∃ T, WitnessSet G F a A T ∧ ∀ B, WitnessSet G F a A B → B.card ≤ T.card := by
  let D := A.powerset.filter (WitnessSet G F a A)
  have emp : WitnessSet G F a A ∅ := ⟨empty_subset _,by simp,by simp⟩
  have non : D.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr emp.sub,emp⟩⟩
  obtain ⟨T,mem,best⟩ := D.exists_max_image card non
  exact ⟨T,(mem_filter.mp mem).2,fun B h => best _ (mem_filter.mpr ⟨mem_powerset.mpr h.sub,h⟩)⟩

omit [Fintype V] in
theorem CoverMatch.fits {f : V → V} (h : CoverMatch G A I f) :
    (A \ I).card ≤ I.card := by
  have sub : (A \ I).image f ⊆ I := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact h.mate p hp
  exact (card_image_iff.mpr h.inj).symm.le.trans (card_le_card sub)

theorem WitnessSet.budget {T : Finset V} (h : WitnessSet G F a A T) (le : F ≤ G)
    (miss : A ⊆ absent F a) (u : MaxStable G A I) :
    T.card + A.card ≤ (A \ I).card + lack F a := by
  have pay := h.external_count le u.ind
  have sub : outsideRows F a A T ⊆ absent F a \ A := filter_subset _ _
  have size := card_le_card sub
  have eq := card_sdiff_add_card_eq_card miss
  change _ ≤ _ + (absent F a).card
  omega

theorem shore_data_exists (G F : SimpleGraph V) (a : V) (A : Finset V)
    (le : F ≤ G) (miss : A ⊆ absent F a) (bin : ∃ g, BinaryOn G A g) :
    ∃ m b q, ShoreData G F a A m b q := by
  obtain ⟨I,hI⟩ := maxStable_exists G A
  by_cases large : 3 ≤ A.card
  · obtain ⟨g,binary⟩ := bin
    obtain ⟨f,matchI⟩ := hI.matching binary
    obtain ⟨T,hT,greatest⟩ := largest_targets G F a A
    let m := (A \ I).card
    let b := m + (2*I.card - lack F a)
    let r := max m T.card
    let q := A.card - r
    have fit : m ≤ I.card := matchI.fits
    have cnt : m + I.card = A.card := card_sdiff_add_card_eq_card hI.sub
    have limited := hI.best T hT.sub hT.ind
    have bound : T.card + A.card ≤ m + lack F a := hT.budget le miss hI
    have small : A.card ≤ lack F a := card_le_card miss
    have rb : r + b ≤ A.card := by unfold r b; omega
    have attain : 3 ≤ A.card → m < A.card - q →
        ∃ K, WitnessSet G F a A K ∧ K.card = A.card - q := by
      intro _ lt
      refine ⟨T,hT,?_⟩
      unfold q r at lt ⊢
      omega
    refine ⟨m,b,q,by unfold b; omega,by unfold q; omega,by unfold q r; omega,
      by unfold b; omega,⟨I,hI,le_rfl,by unfold b; omega⟩,?_,?_,fun _ => ⟨I,hI,rfl⟩,attain⟩
    · intro B _ ok
      have value := greatest B (ok large)
      unfold q r
      omega
    have eq : A.card - q = r := by unfold q; omega
    rw [eq]
    rcases le_total m T.card with mt | tm
    · rw [show r = T.card from max_eq_right mt]
      have inc : T.card ≤ 2*A.card := by omega
      exact (hT.external_missing le hI.ind).trans (Nat.add_le_add_left inc _)
    rw [show r = m from max_eq_left tm]
    omega
  refine ⟨0,0,0,le_rfl,le_rfl,by omega,by omega,⟨I,hI,Nat.zero_le _,by omega⟩,?_,?_,fun h => (large h).elim,
    fun h => (large h).elim⟩
  · intro T sub _
    simpa using card_le_card sub
  have small : A.card ≤ 2 := by omega
  have sq := Nat.mul_le_mul_right A.card small
  simp only [Nat.sub_zero,zero_mul,add_zero]
  omega

end Erdos917
