import Erdos917.Blocks
import Erdos917.Layer

/-!
# Level bounds on a refined load grid

The loss scales by exactly `n^2` when both families are repeated `n`
times. Normalization by `(n*k)^2` will remove that dependence.
-/

namespace Erdos917
open Finset
open scoped Classical

variable {X Y I J : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

/-- Repetition changes the load scale but preserves the row cutoff. -/
theorem replicatedLevels (H : X → Y → Prop) {P : I → Set X} {Q : J → Set Y}
    {μ ν n k : ℕ} (hp : PrivateBound P μ) (hq : PrivateBound Q ν)
    {A : Fin n × I → Finset X} {B : Fin n × J → Finset Y}
    (ha : Balanced (copies P n) k A) (hb : Balanced (copies Q n) k B) (s t : ℕ) :
    (n * k) * (n * k) * ((level (load A) s).card * (level (load B) t).card) ≤
    (∑ x, ∑ y, weight (n * k) s (load A x) * weight (n * k) t (load B y) * gap H x y) +
      n * n * loss (Fintype.card X) (Fintype.card Y) (uncovered H P Q) μ ν k := by
  let S := level (load A) s
  let T := level (load B) t
  let U := level (load A) (s + 1)
  let W := level (load B) (t + 1)
  let H' := completeOutside H U W
  have hs : S ⊆ U := fun _ hx => mem_level.mpr (Nat.le_succ_of_le (mem_level.mp hx))
  have ht : T ⊆ W := fun _ hy => mem_level.mpr (Nat.le_succ_of_le (mem_level.mp hy))
  obtain ⟨R, cert, bound⟩ := cover_targets H hp hq S U T W hs ht k
  obtain ⟨a,ar,ai,al⟩ := ha.blocks s
  obtain ⟨b,br,bi,bl⟩ := hb.blocks t
  have sample := blockBridges H' _ _ a b ar br ai bi R cert
  have pairs : R.card ≤ Fintype.card X * Fintype.card Y := by
    simpa only [Fintype.card_prod] using card_le_univ R
  have point (x : X) (y : Y) :
      (n * k + totalHits a x) * (n * k + totalHits b y) * gap H' x y ≤
        weight (n * k) s (load A x) * weight (n * k) t (load B y) * gap H x y := by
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
  have hmain := sample.trans (Nat.add_le_add sumle (Nat.mul_le_mul_left (n * n * (2 * k)) pairs))
  have htotal := Nat.mul_le_mul_left ((n * k) * (n * k)) bound
  rw [Nat.mul_add] at htotal
  unfold loss
  exact htotal.trans ((Nat.add_le_add_right hmain _).trans_eq (by ring))

end Erdos917
