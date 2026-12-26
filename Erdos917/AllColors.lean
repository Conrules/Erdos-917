import Erdos917.Prune
import Erdos917.TriangleTest

/-!
# The triangle obstruction for arbitrary color choices

The ordered triangles in the construction satisfy a stronger statement.
Even an arbitrary assignment of at most 27000 labels leaves a constant
label on a nonempty subfamily with three linear fiber sizes and large
degree sums. This covers every choice of six-coloring and deletion
maps, including choices different from the prescribed ones.
-/

namespace Erdos917
open SimpleGraph Finset Grid
open scoped Classical

abbrev Ordered (n : ℕ) := (Fin n × Fin n) × Fin n

/-- The three projections obtained by omitting one position. -/
def projectPair {n : ℕ} (i : Fin 3) (z : Ordered n) : Fin n × Fin n :=
  if i = 0 then z.1 else if i = 1 then (z.1.1,z.2) else (z.1.2,z.2)

theorem Triple.triangleCount {n : ℕ} {G : SimpleGraph (Fin n)}
    {A I : Type} [Fintype A] [Fintype I] (T : Triple G A (Option I)) :
    T.triangles.card = Fintype.card I * Fintype.card I * Fintype.card A := by
  let f (v : (I × I) × A) := T.tri v.1.1 v.1.2 v.2
  have inj : Function.Injective f := by
    intro v w h
    have eq : T.tri v.1.1 v.1.2 v.2 = T.tri w.1.1 w.1.2 w.2 := h
    have hi := congrArg (fun p : Ordered n => p.1.1) eq
    have hj := congrArg (fun p : Ordered n => p.1.2) eq
    have ha := congrArg (fun p : Ordered n => p.2) eq
    exact Prod.ext (Prod.ext (Option.some.inj (T.xi hi)) (Option.some.inj (T.yi hj))) (T.zi ha)
  change (univ.image f).card = _
  rw [card_image_of_injective _ inj, card_univ, Fintype.card_prod, Fintype.card_prod]

private theorem count_margin {n t : ℕ} (ht : 0 < t) (up : n ≤ 1824 * t ^ 2) :
    (27000 : ℝ) * (1 / 1000000000 * n * (3 * ((n : ℝ) * n))) <
      ((32 * t ^ 2 * (32 * t ^ 2) * (1024 * t ^ 2) : ℕ) : ℝ) := by
  have hn : (n : ℝ) ≤ 1824 * (t : ℝ) ^ 2 := by exact_mod_cast up
  have le := pow_le_pow_left₀ (Nat.cast_nonneg n) hn 3
  have pos : (0 : ℝ) < (t : ℝ) ^ 6 := by positivity
  push_cast
  linarith only [le,pos]

/-- A monochromatic obstruction for every labeling by a palette of at
most 27000 colors. The family of triangles may depend on the labeling. -/
theorem Triple.allLabels {n t : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (T : Triple G (Board t) (Option (Side t))) (ht : 0 < t) (up : n ≤ 1824 * t ^ 2)
    {C : Type} [Fintype C] (cap : Fintype.card C ≤ 27000)
    (label : Ordered n → C) :
    ∃ S : Finset (Ordered n), S.Nonempty ∧
      (∀ z ∈ S, G.Adj z.1.1 z.1.2 ∧ G.Adj z.1.1 z.2 ∧ G.Adj z.1.2 z.2) ∧
      (∀ z ∈ S, ∀ u ∈ S, label z = label u) ∧
      (∀ z ∈ S, ∀ i : Fin 3, (1/1000000000 : ℝ) * n ≤
        (S.filter fun u => projectPair i u = projectPair i z).card) ∧
      (∀ z ∈ S, (1 + (1/1000000000 : ℝ)) * n <
        (G.degree z.1.1 : ℝ) + G.degree z.1.2) := by
  let q : ℝ := 1/1000000000 * n
  have size : (Fintype.card C : ℝ) * (q *
      (Fintype.card (Fin 3) * (Fintype.card (Fin n × Fin n) : ℝ))) < T.triangles.card := by
    rw [T.triangleCount,card_board,card_side,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    push_cast
    have cap' : (Fintype.card C : ℝ) ≤ 27000 := by exact_mod_cast cap
    have hh := count_margin ht up
    push_cast at hh
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right cap' (by unfold q; positivity)) hh
  obtain ⟨S,sub,ne,mono,rich⟩ := monochromePrune projectPair label T.triangles
    (q := q) (by unfold q; positivity) size
  refine ⟨S,ne,?_,mono,?_,?_⟩
  · intro z hz
    obtain ⟨i,j,a,rfl⟩ := T.from_triangle (sub hz)
    exact ⟨T.xy _ _,T.xz _ _,T.yz _ _⟩
  · intro z hz i
    refine (rich z hz i).trans_eq ?_
    apply congrArg (fun U : Finset (Ordered n) => (U.card : ℝ))
    ext u
    simp only [mem_filter]
  · intro z hz
    obtain ⟨dx,dy⟩ := T.degrees z (sub hz)
    have hn : (n : ℝ) ≤ 1824 * (t : ℝ) ^ 2 := by exact_mod_cast up
    have pos : (0 : ℝ) < (t : ℝ) ^ 2 := by positivity
    rw [card_board] at dx dy
    have dx' : 1024 * (t : ℝ)^2 ≤ G.degree z.1.1 := by exact_mod_cast dx
    have dy' : 1024 * (t : ℝ)^2 ≤ G.degree z.1.2 := by exact_mod_cast dy
    linarith only [dx',dy',hn,pos]

/-- All six entries used by the ordered triangle test. -/
abbrev Label := Fin 6 × Fin 6 × Fin 6 × Fin 5 × Fin 5 × Fin 5

def colors {n : ℕ} (c : Fin n → Fin 6) (w : Fin n → Fin n → Fin n → Fin 5)
    (z : Ordered n) : Label :=
  (c z.1.1,c z.1.2,c z.2,w z.1.1 z.1.2 z.2,w z.1.1 z.2 z.1.2,w z.1.2 z.2 z.1.1)

/-- The graph can be fixed before the colors and deletion maps are
chosen. The conclusion applies even to arbitrary functions of the
specified types, without requiring that they be proper. -/
theorem robustTriangleCounterexample (N : ℕ) :
    ∃ n ≥ N, ∃ (G : SimpleGraph (Fin n)),
      StrictCritical G 6 ∧
      ∀ (c : Fin n → Fin 6) (w : Fin n → Fin n → Fin n → Fin 5),
        ∃ S : Finset (Ordered n), S.Nonempty ∧
        (∀ z ∈ S, G.Adj z.1.1 z.1.2 ∧ G.Adj z.1.1 z.2 ∧ G.Adj z.1.2 z.2) ∧
        (∀ z ∈ S, ∀ u ∈ S, colors c w z = colors c w u) ∧
        (∀ z ∈ S, ∀ i : Fin 3, (1/1000000000 : ℝ) * n ≤
          (S.filter fun u => projectPair i u = projectPair i z).card) ∧
        (∀ z ∈ S, (1 + (1/1000000000 : ℝ)) * n <
          (G.degree z.1.1 : ℝ) + G.degree z.1.2) := by
  let t := N + 1
  have ht : 0 < t := Nat.succ_pos _
  obtain ⟨n,lo,hi,G,strict,_,⟨T⟩⟩ := family t ht
  have large : N ≤ n := by unfold t at lo; nlinarith
  have cap : Fintype.card Label ≤ 27000 := by
    simp only [Label,Fintype.card_prod,Fintype.card_fin]
    decide
  exact ⟨n,large,G,strict,fun c w => T.allLabels ht hi cap (colors c w)⟩

end Erdos917
