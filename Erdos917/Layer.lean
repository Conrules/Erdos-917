import Erdos917.Active

/-!
# The bridge bound at fixed thresholds

This is the counting step of a product lower bound on missing pairs.
Short traces, uncertified edges and collisions with the chosen
representatives are accounted for separately.
-/

namespace Erdos917
open Finset
open scoped Classical

variable {X Y I J : Type*} [Fintype X] [Fintype Y]

/-- Edges for which the two families supply no bridge certificate. -/
noncomputable def uncovered (H : X → Y → Prop) (P : I → Set X) (Q : J → Set Y) : ℕ :=
  (univ.filter fun e : X × Y => H e.1 e.2 ∧ ¬ Certified H P Q e.1 e.2).card

theorem uncovered_eq_zero {H : X → Y → Prop} {P : I → Set X} {Q : J → Set Y}
    (all : ∀ x y, H x y → Certified H P Q x y) : uncovered H P Q = 0 := by
  exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun e _ h => h.2 (all _ _ h.1))

/-- Cover all pairs in a subrectangle by certified targets, missing
pairs, uncovered edges and points of short traces. -/
theorem cover_targets (H : X → Y → Prop) {P : I → Set X} {Q : J → Set Y}
    {μ ν : ℕ} (hp : PrivateBound P μ) (hq : PrivateBound Q ν)
    (S U : Finset X) (T W : Finset Y) (hs : S ⊆ U) (ht : T ⊆ W) (k : ℕ) :
    ∃ R : Finset (X × Y),
      (∀ e ∈ R, Certified (completeOutside H U W)
        (restricted P S U k) (restricted Q T W k) e.1 e.2) ∧
      S.card * T.card ≤ R.card + missing (completeOutside H U W) +
        (uncovered H P Q + (2 * k * μ * Fintype.card Y + Fintype.card X * (2 * k * ν))) := by
  let R := (S ×ˢ T).filter fun e => Certified H P Q e.1 e.2 ∧
    e.1 ∉ short P S k ∧ e.2 ∉ short Q T k
  let N := univ.filter fun e : X × Y => ¬ completeOutside H U W e.1 e.2
  let F := univ.filter fun e : X × Y => H e.1 e.2 ∧ ¬ Certified H P Q e.1 e.2
  let B := short P S k ×ˢ (univ : Finset Y)
  let C := (univ : Finset X) ×ˢ short Q T k
  refine ⟨R,?_,?_⟩
  · intro e he
    obtain ⟨hin,hc,nx,ny⟩ := mem_filter.mp he
    obtain ⟨hx,hy⟩ := mem_product.mp hin
    exact hc.restrict (hs hx) (ht hy) hx hy nx ny
  have cov : S ×ˢ T ⊆ (R ∪ N) ∪ (F ∪ (B ∪ C)) := by
    intro e he
    obtain ⟨hx,hy⟩ := mem_product.mp he
    by_cases hedge : H e.1 e.2
    · by_cases hc : Certified H P Q e.1 e.2
      · by_cases nx : e.1 ∈ short P S k
        · exact mem_union_right _ (mem_union_right _ (mem_union_left _
            (mem_product.mpr ⟨nx,mem_univ _⟩)))
        by_cases ny : e.2 ∈ short Q T k
        · exact mem_union_right _ (mem_union_right _ (mem_union_right _
            (mem_product.mpr ⟨mem_univ _,ny⟩)))
        exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨he,hc,nx,ny⟩))
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hedge,hc⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
        ⟨mem_univ _,fun h => hedge (h (hs hx) (ht hy))⟩))
  have hn : N.card = missing (completeOutside H U W) := by
    rw [missing, Fintype.card_subtype]
  have hb : B.card ≤ 2 * k * μ * Fintype.card Y := by
    unfold B
    rw [card_product, card_univ]
    exact Nat.mul_le_mul_right _ (hp.short_card S k)
  have hc : C.card ≤ Fintype.card X * (2 * k * ν) := by
    unfold C
    rw [card_product, card_univ]
    exact Nat.mul_le_mul_left _ (hq.short_card T k)
  rw [← card_product, ← hn]
  exact (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add
    (card_union_le _ _) ((card_union_le _ _).trans (Nat.add_le_add (le_refl _)
      ((card_union_le _ _).trans (Nat.add_le_add hb hc))))))

/-- A retained point contributes a baseline of `k` and its row load. -/
def weight (k s d : ℕ) : ℕ := if d ≤ s + 1 then k + d else 0

/-- A uniform error term for all thresholds. -/
def loss (a b m μ ν k : ℕ) : ℕ :=
  k * k * (m + (2 * k * μ * b + a * (2 * k * ν))) + 2 * k * (a * b)

variable [Fintype I] [Fintype J]

/-- The finite counting inequality at an arbitrary pair of thresholds. -/
theorem layerBound (H : X → Y → Prop) {P : I → Set X} {Q : J → Set Y}
    {μ ν k : ℕ} (hp : PrivateBound P μ) (hq : PrivateBound Q ν)
    {A : I → Finset X} {B : J → Finset Y}
    (ha : Balanced P k A) (hb : Balanced Q k B) (s t : ℕ) :
    k * k * ((level (load A) s).card * (level (load B) t).card) ≤
    (∑ x, ∑ y, weight k s (load A x) * weight k t (load B y) * gap H x y) +
      loss (Fintype.card X) (Fintype.card Y) (uncovered H P Q) μ ν k := by
  let S := level (load A) s
  let T := level (load B) t
  let U := level (load A) (s + 1)
  let W := level (load B) (t + 1)
  let H' := completeOutside H U W
  have hs : S ⊆ U := fun _ hx => mem_level.mpr (Nat.le_succ_of_le (mem_level.mp hx))
  have ht : T ⊆ W := fun _ hy => mem_level.mpr (Nat.le_succ_of_le (mem_level.mp hy))
  obtain ⟨R, cert, bound⟩ := cover_targets H hp hq S U T W hs ht k
  obtain ⟨a,ar,ai,al⟩ := ha.samples s
  obtain ⟨b,br,bi,bl⟩ := hb.samples t
  have sample := sampledBridges H' _ _ a b ar br ai bi R cert
  have pairs : R.card ≤ Fintype.card X * Fintype.card Y := by
    simpa only [Fintype.card_prod] using card_le_univ R
  have point (x : X) (y : Y) :
      (k + hits a x) * (k + hits b y) * gap H' x y ≤
        weight k s (load A x) * weight k t (load B y) * gap H x y := by
    by_cases lx : load A x ≤ s + 1
    · by_cases ly : load B y ≤ t + 1
      · have eq : gap H' x y = gap H x y := by
          simp [gap, H', completeOutside, U, W, lx, ly]
        rw [eq, weight, if_pos lx, weight, if_pos ly]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.add_le_add_left (al x) _)
          (Nat.add_le_add_left (bl y) _))
      · simp [gap, H', completeOutside, W, ly]
    · simp [gap, H', completeOutside, U, lx]
  have sumle := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => point x y
  have hmain := sample.trans (Nat.add_le_add sumle (Nat.mul_le_mul_left (2 * k) pairs))
  have htotal := Nat.mul_le_mul_left (k * k) bound
  rw [Nat.mul_add] at htotal
  unfold loss
  exact htotal.trans ((Nat.add_le_add_right hmain _).trans_eq (by ac_rfl))

end Erdos917
