import Erdos917.Private
import Erdos917.Critical
import Mathlib.Data.Fintype.Prod

/-!
# Private sets and induced matchings

Split the private edges by ordered color pair in any proper coloring.
Each part is an induced matching. Six colors give at most thirty parts.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V X I D : Type*} {G : SimpleGraph V} {m k : ℕ}

/-- Two indexed independent sets, with exactly the matching edges
between them. The cross condition forces injectivity on both sides. -/
structure InducedMatching (G : SimpleGraph V) (f g : D → V) : Prop where
  left : ∀ i j, ¬ G.Adj (f i) (f j)
  right : ∀ i j, ¬ G.Adj (g i) (g j)
  cross : ∀ i j, G.Adj (f i) (g j) ↔ i = j

theorem InducedMatching.endpoints {f g : D → V} (h : InducedMatching G f g) :
    Function.Injective f ∧ Function.Injective g ∧ ∀ i j, f i ≠ g j := by
  have edge (i : D) := (h.cross i i).mpr rfl
  refine ⟨fun i j e => (h.cross i j).mp (by rw [e]; exact edge j),
    fun i j e => (h.cross i j).mp (by rw [← e]; exact edge i), ?_⟩
  intro i j e
  apply h.right i j
  rw [← e]
  exact (edge i).symm

/-- A bound on the number of edges of an induced matching. -/
def MatchingBound (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ n : ℕ, ∀ f g : Fin n → V, InducedMatching G f g → n ≤ m

theorem MatchingBound.card (h : MatchingBound G m) [Fintype D] {f g : D → V}
    (hm : InducedMatching G f g) : Fintype.card D ≤ m := by
  let e := (Fintype.equivFin D).symm
  exact h _ (f ∘ e) (g ∘ e) ⟨fun i j => hm.left _ _, fun i j => hm.right _ _,
    fun i j => (hm.cross _ _).trans e.injective.eq_iff⟩

private theorem sum_cells [Fintype D] (a b : D → Fin k) :
    (∑ i, ∑ j, (univ.filter fun x => a x = i ∧ b x = j).card) = Fintype.card D := by
  have hx (i j : Fin k) : (univ.filter fun x => a x = i ∧ b x = j).card =
      ∑ x, if a x = i then (if b x = j then 1 else 0) else 0 := by
    simp only [← ite_and, sum_boole, Nat.cast_id]
  simp_rw [hx]
  conv_lhs =>
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm]
  simp

private theorem off_diagonal (k m : ℕ) :
    (∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else m) = k * (k-1) * m := by
  have row (i : Fin k) : (∑ j, if i = j then 0 else m) = (k - 1) * m := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    have e (j : Fin k) (hj : j ∈ univ.erase i) : (if i = j then 0 else m) = m :=
      if_neg (mem_erase.mp hj).1.symm
    rw [sum_congr rfl e, sum_const, card_erase_of_mem (mem_univ i)]
    simp
  simp only [row, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

/-- Neighborhood traces, allowing arbitrary maps on either side. -/
def traces (G : SimpleGraph V) (x : X → V) (p : I → V) (i : I) : Set X :=
  {u | G.Adj (x u) (p i)}

/-- In a `k`-colorable graph having no induced matching of size
`m + 1`, every private set has size at most `k * (k-1) * m`. -/
theorem MatchingBound.privateBound (h : MatchingBound G m) (hc : G.Colorable k)
    (x : X → V) (p : I → V) : PrivateBound (traces G x p) (k * (k-1) * m) := by
  obtain ⟨c⟩ := hc
  intro S priv
  choose w hw using fun u : S => priv u.val u.property
  let f (u : S) := x u.val
  let g (u : S) := p (w u)
  have cross (u v : S) : G.Adj (f u) (g v) ↔ u = v := by
    exact ⟨fun adj => Subtype.ext ((hw v).2 u.val u.property adj),
      fun he => he.symm ▸ (hw v).1⟩
  let a (u : S) := c (f u)
  let b (u : S) := c (g u)
  let T (i j : Fin k) := univ.filter fun u => a u = i ∧ b u = j
  have cell (i j : Fin k) : (T i j).card ≤ if i = j then 0 else m := by
    have same (u : T i j) : c (f u.val) = i ∧ c (g u.val) = j :=
      (mem_filter.mp u.property).2
    split
    · next hij =>
      apply Nat.le_of_eq
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨h1,h2⟩ := same ⟨u,hu⟩
      exact c.valid ((cross u u).mpr rfl) (h1.trans (hij.trans h2.symm))
    · rw [← Fintype.card_coe]
      apply h.card (f := fun u : T i j => f u.val) (g := fun u => g u.val)
      exact ⟨fun u v adj => c.valid adj ((same u).1.trans (same v).1.symm),
        fun u v adj => c.valid adj ((same u).2.trans (same v).2.symm),
        fun u v => (cross _ _).trans Subtype.val_injective.eq_iff⟩
  rw [← Fintype.card_coe, ← sum_cells a b, ← off_diagonal]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => cell i j

end Erdos917
