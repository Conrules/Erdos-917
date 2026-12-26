import Erdos917.Anchors

/-!
# Independent shores

If the shore is independent, the private edges need only be grouped
by the color of the blocker. An edge deletion within the triangle
supplies five colors on the blockers.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V X I : Type*} {G : SimpleGraph V} {m k : ℕ}

/-- For an independent shore it suffices to color the witnesses. -/
theorem MatchingBound.independent (h : MatchingBound G m)
    (x : X → V) (p : I → V) (ind : ∀ u v, ¬ G.Adj (x u) (x v))
    (c : I → Fin k) (proper : ∀ i j, G.Adj (p i) (p j) → c i ≠ c j) :
    PrivateBound (traces G x p) (k * m) := by
  intro S priv
  choose w hw using fun u : S => priv u.val u.property
  let f (u : S) := x u.val
  let g (u : S) := p (w u)
  let d (u : S) := c (w u)
  have cross (u v : S) : G.Adj (f u) (g v) ↔ u = v :=
    ⟨fun adj => Subtype.ext ((hw v).2 u.val u.property adj),
      fun he => he.symm ▸ (hw v).1⟩
  let T (i : Fin k) := univ.filter fun u => d u = i
  have cell (i : Fin k) : (T i).card ≤ m := by
    have same (u : T i) : c (w u.val) = i := (mem_filter.mp u.property).2
    rw [← Fintype.card_coe]
    apply h.card (f := fun u : T i => f u.val) (g := fun u => g u.val)
    exact ⟨fun _ _ => ind _ _,
      fun u v adj => proper _ _ adj ((same u).trans (same v).symm),
      fun _ _ => (cross _ _).trans Subtype.val_injective.eq_iff⟩
  calc
    S.card = ∑ u : S, ∑ i, if d u = i then 1 else 0 := by simp
    _ = ∑ i, (T i).card := by rw [sum_comm]; simp only [sum_boole, Nat.cast_id, T]
    _ ≤ ∑ _i : Fin k, m := sum_le_sum fun i _ => cell i
    _ = _ := by simp

variable {U W : Set V} {a b c : V}

/-- The opposite anchor is adjacent to `b`, so no potential blocker
equals `b`. A coloring after deleting an edge incident with `b` can
therefore be used on the blockers. -/
theorem EdgeCritical.privateBlockers (crit : EdgeCritical G 5)
    (hm : MatchingBound G m) (hab : G.Adj a b)
    (ind : ∀ u ∈ U, ∀ v ∈ U, ¬ G.Adj u v) :
    PrivateBound (blockerRows G a U) (5*m) := by
  obtain ⟨g,hg⟩ := colorable_delete_iff.mp (crit.erase hab)
  have ne (p : blockers G a U) : p.val ≠ b :=
    fun he => p.property.1 (he.symm ▸ hab)
  refine hm.independent (fun u : U => u.val) (fun p : blockers G a U => p.val)
    (fun u v => ind _ u.property _ v.property) (fun p => g p.val) ?_
  intro p q hpq he
  rcases Sym2.eq_iff.mp (hg hpq he) with h | h
  · exact ne q h.2
  · exact ne p h.1

variable [Fintype V]

/-- A factor of five in the matching term for two independent shores. -/
theorem Anchors.independentRectangle (h : Anchors G a b c U W) (crit : EdgeCritical G 5)
    (hu : ∀ u ∈ U, ∀ v ∈ U, ¬ G.Adj u v)
    (hw : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v)
    (hm : MatchingBound G m) (hk : 0 < k) :
    capacity (Fintype.card U) (Fintype.card (blockers G a U)) *
      capacity (Fintype.card W) (Fintype.card (blockers G b W)) ≤
    missing (across G U W) +
      allowance (Fintype.card U) (Fintype.card W) 0 (5*m) (5*m) k := by
  have main := rectangleBound (across G U W) (crit.privateBlockers hm h.ab hu)
    (crit.privateBlockers hm h.ab.symm hw) hk
  rw [uncovered_eq_zero (h.certified crit)] at main
  exact main

end Erdos917
