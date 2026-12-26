import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# Balancing a finite collection of representatives

Each row chooses up to `k` distinct points. Minimizing the sum of
squared loads gives a local exchange inequality. In particular if a
row contains `k` points of load at most `s`, its representatives all
have load at most `s + 1`. Empty rows and repeated rows are allowed.
-/

namespace Erdos917
open Finset
open scoped Classical

variable {X I : Type*} [Fintype X] [Fintype I]

/-- The number of rows using a point. -/
noncomputable def load (A : I → Finset X) (x : X) : ℕ :=
  ∑ i, if x ∈ A i then 1 else 0

omit [Fintype X] in
theorem load_le (A : I → Finset X) (x : X) : load A x ≤ Fintype.card I := by
  simp only [load, sum_boole, Nat.cast_id]
  exact card_le_univ _

theorem sum_load (A : I → Finset X) : ∑ x, load A x = ∑ i, (A i).card := by
  unfold load
  rw [sum_comm]
  simp

/-- The prescribed row sizes and the exchange condition. -/
structure Balanced (P : I → Set X) (k : ℕ) (A : I → Finset X) : Prop where
  subset : ∀ i, ∀ x ∈ A i, x ∈ P i
  size : ∀ i, (A i).card = min k (univ.filter (· ∈ P i)).card
  swap : ∀ i, ∀ u ∈ A i, ∀ v ∈ P i, v ∉ A i → load A u ≤ load A v + 1

private theorem swap_cost (D E : X → ℕ) {u v : X} (huv : u ≠ v)
    (h : ∀ x, E x + (if x = u then 1 else 0) =
      D x + (if x = v then 1 else 0))
    (hmin : ∑ x, D x ^ 2 ≤ ∑ x, E x ^ 2) : D u ≤ D v + 1 := by
  have sq (x : X) : E x ^ 2 + (if x = u then 2 * D u else 0) =
      D x ^ 2 + (if x = v then 2 * D v + 1 else 0) +
        (if x = u then 1 else 0) := by
    have hx := h x
    by_cases hu : x = u
    · subst x
      simp only [ite_true, if_neg huv, add_zero] at hx ⊢
      rw [← hx]
      ring
    by_cases hv : x = v
    · subst x
      simp only [ite_true, if_neg hu, add_zero] at hx ⊢
      rw [hx]
      ring
    simp only [if_neg hu, if_neg hv, add_zero] at hx ⊢
    rw [hx]
  have he := sum_congr (s₁ := univ) rfl (fun x _ => sq x)
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at he
  omega

/-- A simultaneous choice with the exchange condition exists, without
probability distributions or a compactness argument. -/
theorem exists_balanced (P : I → Set X) (k : ℕ) : ∃ A, Balanced P k A := by
  let row (i : I) := univ.filter (· ∈ P i)
  let ok (A : I → Finset X) := ∀ i, A i ⊆ row i ∧ (A i).card = min k (row i).card
  let pool := univ.filter ok
  have nonempty : pool.Nonempty := by
    choose B hB hb using fun i => exists_subset_card_eq (min_le_right k (row i).card)
    exact ⟨B,mem_filter.mpr ⟨mem_univ _,fun i => ⟨hB i,hb i⟩⟩⟩
  obtain ⟨A,ha,hmin⟩ := exists_min_image pool (fun A => ∑ x, load A x ^ 2) nonempty
  have good : ok A := (mem_filter.mp ha).2
  refine ⟨A, fun i x hx => (mem_filter.mp ((good i).1 hx)).2, fun i => (good i).2, ?_⟩
  intro i u hu v hv hn
  have huv : u ≠ v := fun h => hn (h ▸ hu)
  let B (j : I) := if j = i then insert v ((A i).erase u) else A j
  have hb : B ∈ pool := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro j
    by_cases hj : j = i
    · subst j
      simp only [B, ite_true]
      refine ⟨insert_subset (mem_filter.mpr ⟨mem_univ _,hv⟩)
        ((erase_subset _ _).trans (good i).1), ?_⟩
      rw [card_insert_of_notMem (fun h => hn (mem_of_mem_erase h)),
        card_erase_of_mem hu, Nat.sub_add_cancel (card_pos.mpr ⟨u,hu⟩)]
      exact (good i).2
    · simpa only [B, if_neg hj] using good j
  refine swap_cost (load A) (load B) huv ?_ (hmin B hb)
  intro x
  let d (z : X) (j : I) := if j = i then (if x = z then 1 else 0) else 0
  have eql : ∑ j, ((if x ∈ B j then 1 else 0) + d u j) =
      ∑ j, ((if x ∈ A j then 1 else 0) + d v j) := by
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst j
      by_cases xu : x = u
      · subst x
        simp [B, d, hu, huv]
      by_cases xv : x = v
      · subst x
        simp [B, d, hn, huv.symm]
      simp [B, d, xv, xu]
    · simp [B, d, hj]
  simpa only [load, sum_add_distrib, d, sum_ite_eq', mem_univ, ite_true] using eql

variable {P : I → Set X} {k : ℕ} {A : I → Finset X}

theorem Balanced.total (h : Balanced P k A) :
    ∑ x, load A x ≤ Fintype.card I * k := by
  rw [sum_load]
  calc
    _ ≤ ∑ _i : I, k := sum_le_sum fun i _ => (h.size i).le.trans (min_le_left _ _)
    _ = _ := by simp

/-- Points below a load threshold. -/
noncomputable def level (D : X → ℕ) (s : ℕ) : Finset X :=
  univ.filter fun x => D x ≤ s

@[simp] theorem mem_level {D : X → ℕ} {s : ℕ} {x : X} :
    x ∈ level D s ↔ D x ≤ s := by simp [level]

/-- A row meeting the lower level in at least `k` points has all its
chosen points in the next level. -/
theorem Balanced.support (h : Balanced P k A) (i : I) (s : ℕ)
    (hi : k ≤ ((level (load A) s).filter (· ∈ P i)).card) :
    (A i).card = k ∧ A i ⊆ level (load A) (s + 1) := by
  let S := (level (load A) s).filter (· ∈ P i)
  have subs : S ⊆ univ.filter (· ∈ P i) :=
    filter_subset_filter _ (subset_univ _)
  have c : (A i).card = k := (h.size i).trans (min_eq_left (hi.trans (card_le_card subs)))
  refine ⟨c, ?_⟩
  intro u hu
  by_cases hlow : load A u ≤ s
  · exact mem_level.mpr (Nat.le_succ_of_le hlow)
  have hne : u ∉ S := fun hmem => hlow (mem_level.mp (mem_filter.mp hmem).1)
  have lt : ((A i).erase u).card < S.card := (card_erase_lt_of_mem hu).trans_le (c.le.trans hi)
  obtain ⟨v,hv,hv'⟩ := exists_mem_notMem_of_card_lt_card lt
  have hnv : v ∉ A i :=
    fun ha => hv' (mem_erase.mpr ⟨fun he => hne (he ▸ hv),ha⟩)
  exact mem_level.mpr ((h.swap i u hu v (mem_filter.mp hv).2 hnv).trans
    (Nat.add_le_add_right (mem_level.mp (mem_filter.mp hv).1) 1))

end Erdos917
