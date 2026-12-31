import Erdos917.ProfilePoolColors

/-!
# Anchoring the two principal colors at any accepted column
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d α μ : ℕ} {q θ β δ E τ η : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}
  {Ω : ℝ} {κ ν : ℕ}
  {D H X₁ Y₁ : Finset V} {i j : Fin 5} {M m l t g : ℝ}

/-- The two sets use opposite orientations in every normalized deletion.
The second and third fields fix the order when the column is accepted. -/
structure Anchors (G : SimpleGraph V) (A X Y : Finset V) (r : ℕ) : Prop where
  cross : ∀ {x y f}, x ∈ A → y ∈ X ∪ Y → Dye G x y r f →
    ((∀ v ∈ X, f v ≠ 2) ∧ ∀ w ∈ Y, f w ≠ 1) ∨
    ((∀ v ∈ X, f v ≠ 1) ∧ ∀ w ∈ Y, f w ≠ 2)
  first : ∀ {x y f}, x ∈ A → y ∈ X → Dye G x y r f →
    (∀ v ∈ X, f v ≠ 2) ∧ ∀ w ∈ Y, f w ≠ 1
  last : ∀ {x y f}, x ∈ A → y ∈ Y → Dye G x y r f →
    (∀ v ∈ X, f v ≠ 1) ∧ ∀ w ∈ Y, f w ≠ 2

theorem Anchors.swap (e : Anchors G A X Y r) : Anchors G A Y X r := by
  refine ⟨?_,fun a b c => (e.last a b c).symm,fun a b c => (e.first a b c).symm⟩
  intro x y f ax yt c
  rw [union_comm] at yt
  exact (e.cross ax yt c).elim (fun t => .inr t.symm) (fun t => .inl t.symm)

theorem Parts.margin_q (s : Parts G A B C O q θ r) : (r:ℝ) < A.card*q := by
  obtain ⟨x,ax⟩ := card_pos.mp (Nat.cast_pos.mp s.pos)
  linarith only [s.deg_A ax,hits_le G B x]

theorem View.sees_third (v : View G A B C r x y f) (sub : W ⊆ C)
    (big : (r:ℝ) < (hits G W y).card) : ∃ w ∈ W, f w = 2 := by
  by_contra! none
  have le : (near G W y).card ≤ r := by
    apply le_trans _ v.third
    apply card_le_card_of_injOn (fun w : W => (⟨w.val,sub w.property⟩ : C))
    · intro w m
      exact mem_filter.mpr ⟨near_iff.mpr ((near_iff (u := w)).mp m),none _ w.property⟩
    · intro u _ w _ eq
      exact Subtype.ext (congrArg (fun t : C => t.val) eq)
  rw [near_hits] at le
  exact not_le.mpr big (Nat.cast_le.mpr le)

theorem Pools.anchors (h : Pools G A B C q θ P Q) (s : Parts G A B C O q θ r)
    (crit : EdgeCritical G 5) : Anchors G A (B \ P) (C \ Q) r := by
  refine ⟨fun ax yt c => h.dichotomy s crit ax
    (union_subset_union sdiff_subset sdiff_subset yt) c,?_,?_⟩
  · intro x y f ax yb c
    have e := h.dichotomy s crit ax (mem_union_left _ (sdiff_subset yb)) c
    obtain ⟨w,wm,eq⟩ := (s.in_view crit ax (sdiff_subset yb) c).sees_third sdiff_subset
      (s.margin_q.trans (h.B_hits s yb))
    exact e.resolve_right fun t => t.2 w wm eq
  · intro x y f ax yc c
    have e := h.dichotomy s crit ax (mem_union_right _ (sdiff_subset yc)) c
    obtain ⟨v,vm,eq⟩ := (s.flip.in_view crit ax (sdiff_subset yc) c).sees_third sdiff_subset
      (s.margin_q.trans (h.C_hits yc))
    exact e.resolve_left fun t => t.1 v vm eq

end Erdos917.Profile
