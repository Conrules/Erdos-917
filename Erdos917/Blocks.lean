import Erdos917.Active

/-!
# Refining the load grid

Balance several copies of each row, then average over a single copy
index on each shore. Only one copy per row is ever used in a bridge
count. Increasing the number of copies refines the load grid without
increasing either the short-trace cutoff or the collision probability.
-/

namespace Erdos917
open Finset
open scoped Classical

variable {X Y I J : Type*} [Fintype X] [Fintype I] {k n : ℕ}

/-- Repeat a family of rows `n` times. -/
def copies (P : I → Set X) (n : ℕ) (p : Fin n × I) : Set X := P p.2

/-- Total number of occurrences over the separate copy indices. -/
noncomputable def totalHits (a : Fin n → Fin k → I → X) (x : X) : ℕ :=
  ∑ c, hits (a c) x

/-- The total load bounds the number of occurrences over all copies. -/
theorem Balanced.blocks {P : I → Set X} {A : Fin n × I → Finset X}
    (h : Balanced (copies P n) k A) (s : ℕ) :
    let S := level (load A) s
    let U := level (load A) (s + 1)
    ∃ a : Fin n → Fin k → {i // active P S k i} → X,
      (∀ c t i, a c t i ∈ restricted P S U k i) ∧
      (∀ c i, Function.Injective fun t => a c t i) ∧ ∀ x, totalHits a x ≤ load A x := by
  intro S U
  let L := {i // active P S k i}
  have hl (c : Fin n) (i : L) : (A (c,i.val)).card = k ∧ A (c,i.val) ⊆ U :=
    h.support (c,i.val) s i.property
  let e (c : Fin n) (i : L) := (equivFinOfCardEq (hl c i).1).symm
  let a (c : Fin n) (t : Fin k) (i : L) := (e c i t).val
  have mem (c : Fin n) (t : Fin k) (i : L) : a c t i ∈ A (c,i.val) := (e c i t).property
  have inj (c : Fin n) (i : L) : Function.Injective fun t => a c t i :=
    fun _ _ he => (e c i).injective (Subtype.ext he)
  refine ⟨a,fun c t i => ⟨h.subset _ _ (mem c t i),(hl c i).2 (mem c t i)⟩,inj,?_⟩
  intro x
  unfold totalHits load
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun c _ => ?_
  unfold hits
  rw [sum_comm]
  calc
    _ ≤ ∑ i : L, if x ∈ A (c,i.val) then 1 else 0 := by
      apply sum_le_sum
      intro i _
      by_cases hx : x ∈ A (c,i.val)
      · rw [if_pos hx]
        exact collision_le_one _ (inj c i) x
      · have ne (t : Fin k) : a c t i ≠ x := fun he => hx (he ▸ mem c t i)
        simp [hx,ne]
    _ ≤ _ := by
      rw [← Fintype.sum_subtype_add_sum_subtype (active P S k)]
      exact Nat.le_add_right _ _

variable [Fintype Y] [Fintype J]

private theorem block_sum (F : Fin n → X → ℕ) (G : Fin n → Y → ℕ) (C : X → Y → ℕ) :
    ∑ c, ∑ d, ∑ x, ∑ y, F c x * G d y * C x y =
      ∑ x, ∑ y, (∑ c, F c x) * (∑ d, G d y) * C x y := by
  simp only [sum_mul, mul_sum]
  conv_lhs =>
    enter [2,c]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_lhs =>
    enter [2,c]
    rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

/-- Sum the sampling inequality over all choices of a left block and
a right block. -/
theorem blockBridges (H : X → Y → Prop) (P : I → Set X) (Q : J → Set Y)
    (a : Fin n → Fin k → I → X) (b : Fin n → Fin k → J → Y)
    (ha : ∀ c t i, a c t i ∈ P i) (hb : ∀ d u j, b d u j ∈ Q j)
    (injA : ∀ c i, Function.Injective fun t => a c t i)
    (injB : ∀ d j, Function.Injective fun u => b d u j)
    (T : Finset (X × Y)) (ht : ∀ e ∈ T, Certified H P Q e.1 e.2) :
    (n * k) * (n * k) * (T.card + missing H) ≤
      (∑ x, ∑ y, (n * k + totalHits a x) * (n * k + totalHits b y) * gap H x y) +
        n * n * (2 * k) * T.card := by
  let F (c : Fin n) (x : X) := k + hits (a c) x
  let G (d : Fin n) (y : Y) := k + hits (b d) y
  have main := sum_le_sum (s := univ) fun c _ => sum_le_sum (s := univ) fun d _ =>
    sampledBridges H P Q _ _ (ha c) (hb d) (injA c) (injB d) T ht
  have eqn := block_sum F G (gap H)
  simp only [F, G, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at eqn
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at main
  rw [eqn] at main
  unfold totalHits
  refine le_trans (le_of_eq ?_) (le_trans main (le_of_eq ?_)) <;> ring

end Erdos917
